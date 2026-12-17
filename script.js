/* Golden Stardust Particle Portrait
   Samples portrait.jpg (brightness, colour, edges, facial focus areas) into
   thousands of randomly placed particles that gather, float, sparkle, scatter
   and re-form in a continuous loop. */
(() => {
  'use strict';

  const canvas = document.getElementById('stage');
  const ctx = canvas.getContext('2d', { alpha: false });
  const reduceMotion = matchMedia('(prefers-reduced-motion: reduce)').matches;
  const params = new URLSearchParams(location.search);
  const startAt = parseFloat(params.get('t')) || 0;
  const DISPLAY_NAME = (params.get('name') || 'Srijana ji').trim() || 'Srijana ji';

  /* ---------- timeline (seconds) ---------- */
  const APPEAR_MAX = 1.35;  // particles fade in at scattered positions
  const GATHER_AT  = 0.95;  // gathering starts
  const FORMED_AT  = 4.0;   // portrait + heart + name have settled
  const DISSOLVE_AT = 12.5; // scatter before the loop restarts
  const CYCLE_END  = 15.5;

  /* ---------- helpers ---------- */
  const rnd = Math.random;
  const clamp = (x, a = 0, b = 1) => (x < a ? a : x > b ? b : x);
  const smooth = x => { x = clamp(x); return x * x * (3 - 2 * x); };
  const easeIO = x => { x = clamp(x); return x < 0.5 ? 4 * x * x * x : 1 - Math.pow(-2 * x + 2, 3) / 2; };
  const TAU = Math.PI * 2;

  /* ---------- state ---------- */
  let W = 0, H = 0, DPR = 1, size = 1, sizeH = 1, ox = 0, oy = 0, k = 1, M = 1;
  let N = 0, drawN = 0, decorFrom = 0, aspect = 1, nameAspect = 2.5, built = false;
  const NAME_FONT_PX = 52;
  const NAME_FONT = `italic 600 ${NAME_FONT_PX}px "Cormorant Garamond", Georgia, "Times New Roman", serif`;
  let T = startAt, clock = 0, last = 0, exAcc = 0;
  let frames = 0, frameSum = 0;

  /* particle arrays (typed for speed) */
  let hu, hv, hx, hy, dia, alpha0, bucket, ph, fq, amp, spark, twS, partKind;
  let sa, sr, appearT, delay, dur, curve, dOut, durOut, exT, exD, exX, exY;

  const PK_FACE = 0, PK_HEART = 1, PK_NAME = 2;

  /* ---------- sprites: soft golden glow, 8 colour steps gold -> warm white ---------- */
  const SPR = 64, BUCKETS = 8;
  const sprites = [];
  (function makeSprites() {
    for (let b = 0; b < BUCKETS; b++) {
      const t = b / (BUCKETS - 1);
      const r = 255, g = Math.round(168 + 72 * t), bl = Math.round(46 + 160 * t);
      const c = document.createElement('canvas');
      c.width = c.height = SPR;
      const x = c.getContext('2d');
      const grd = x.createRadialGradient(SPR / 2, SPR / 2, 0, SPR / 2, SPR / 2, SPR / 2);
      grd.addColorStop(0.00, 'rgba(255,248,228,1)');
      grd.addColorStop(0.30, `rgba(${r},${Math.min(255, g + 22)},${Math.min(255, bl + 40)},0.95)`);
      grd.addColorStop(0.48, `rgba(${r},${g},${bl},0.42)`);
      grd.addColorStop(0.70, `rgba(${r},${Math.round(g * 0.82)},${Math.round(bl * 0.5)},0.10)`);
      grd.addColorStop(1.00, 'rgba(255,150,40,0)');
      x.fillStyle = grd;
      x.fillRect(0, 0, SPR, SPR);
      sprites.push(c);
    }
  })();

  /* ---------- facial focus areas (normalised image coords) ---------- */
  const FOCI = [
    [0.472, 0.351, 0.045, 0.8], // eye
    [0.642, 0.375, 0.045, 0.8], // eye
    [0.470, 0.310, 0.055, 0.6], // brow
    [0.642, 0.330, 0.055, 0.6], // brow
    [0.536, 0.467, 0.050, 0.9], // nose
    [0.536, 0.541, 0.055, 1.3], // lips
    [0.568, 0.227, 0.030, 1.0], // forehead mark
    [0.550, 0.450, 0.150, 0.25] // overall face
  ];

  /* ---------- build particles from the photograph ---------- */
  function build(img) {
    // frame the head and upper body: crop window in original image coordinates
    const CU0 = 0.20, CU1 = 0.90, CV0 = 0.03, CV1 = 0.86;
    const SW = 300, SH = Math.round(SW * ((CV1 - CV0) * img.height) / ((CU1 - CU0) * img.width));
    aspect = SH / SW;
    const off = document.createElement('canvas');
    off.width = SW; off.height = SH;
    const o = off.getContext('2d', { willReadFrequently: true });
    o.drawImage(img, CU0 * img.width, CV0 * img.height, (CU1 - CU0) * img.width, (CV1 - CV0) * img.height, 0, 0, SW, SH);
    const px = o.getImageData(0, 0, SW, SH).data;

    const lum = new Float32Array(SW * SH);
    for (let i = 0; i < SW * SH; i++) {
      lum[i] = (0.299 * px[i * 4] + 0.587 * px[i * 4 + 1] + 0.114 * px[i * 4 + 2]) / 255;
    }

    // local contrast: subtract a blurred copy so small facial features stand out from flat skin
    const blur = boxBlur(boxBlur(lum, SW, SH, 9), SW, SH, 9);
    const lc = new Float32Array(SW * SH);
    for (let i = 0; i < lc.length; i++) lc[i] = clamp(lum[i] + 2.4 * (lum[i] - blur[i]));

    const dens = new Float32Array(SW * SH);
    const tone = new Float32Array(SW * SH);
    const cdf = new Float64Array(SW * SH);
    let total = 0;

    for (let y = 0; y < SH; y++) {
      for (let x = 0; x < SW; x++) {
        const i = y * SW + x, U = (x + 0.5) / SW, V = (y + 0.5) / SH;
        const u = CU0 + U * (CU1 - CU0), v = CV0 + V * (CV1 - CV0); // original-image coords
        const r = px[i * 4], g = px[i * 4 + 1], b = px[i * 4 + 2];
        const L = lc[i];

        // edge strength (Sobel) -> eyes, lips, hair strands, face outline
        const x0 = Math.max(0, x - 1), x1 = Math.min(SW - 1, x + 1);
        const y0 = Math.max(0, y - 1), y1 = Math.min(SH - 1, y + 1);
        const gx = (lum[y0 * SW + x1] + 2 * lum[y * SW + x1] + lum[y1 * SW + x1]) -
                   (lum[y0 * SW + x0] + 2 * lum[y * SW + x0] + lum[y1 * SW + x0]);
        const gy = (lum[y1 * SW + x0] + 2 * lum[y1 * SW + x] + lum[y1 * SW + x1]) -
                   (lum[y0 * SW + x0] + 2 * lum[y0 * SW + x] + lum[y0 * SW + x1]);
        const e = clamp(Math.hypot(gx, gy) * 1.1);

        // subject mask: face + hair + shoulders stay, surroundings fade out
        const fx = (u - 0.54) / 0.32, fy = (v - 0.50) / 0.60;
        const face = Math.exp(-(fx * fx + fy * fy));
        const bx = (u - 0.45) / 0.55, by = (v - 0.98) / 0.32;
        const body = 0.55 * Math.exp(-(bx * bx + by * by));
        let mask = Math.max(face, body);

        // suppress pink wall, white toy and curtain
        const mx = Math.max(r, g, b), mn = Math.min(r, g, b);
        const sat = mx ? (mx - mn) / mx : 0;
        if (r > g * 1.3 && b > g * 1.15 && sat > 0.35 && L > 0.2) mask *= 0.15;
        if (sat < 0.15 && L > 0.6) mask *= 0.2;
        if (u > 0.82 && v > 0.45) mask *= 0.4;

        const m = Math.min(U, 1 - U, V, 1 - V);
        mask *= smooth(m / 0.07);

        let focal = 0;
        for (const f of FOCI) {
          const dx = u - f[0], dy = v - f[1];
          focal += f[3] * Math.exp(-(dx * dx + dy * dy) / (2 * f[2] * f[2]));
        }

        dens[i] = mask * (0.012 + 2.2 * Math.pow(L, 2.7) + 0.45 * e * L) * (1 + 0.8 * focal);
        tone[i] = clamp(L * 1.2 + e * 0.15);
        total += dens[i];
        cdf[i] = total;
      }
    }

    const isSmall = Math.min(innerWidth, innerHeight) < 600 || innerWidth * innerHeight < 520000;
    const nFace = isSmall ? 14000 : 26000;
    const nDust = Math.round(nFace * 0.012);
    const nHeart = isSmall ? 1100 : 2000;
    const nameSample = sampleNamePoints(DISPLAY_NAME, isSmall ? 1300 : 2200);
    const namePts = nameSample.points;
    nameAspect = nameSample.aspect;
    const nName = namePts.length;
    N = nFace + nDust + nHeart + nName;
    drawN = N;

    const F = () => new Float32Array(N);
    hu = F(); hv = F(); hx = F(); hy = F(); dia = F(); alpha0 = F(); ph = F(); fq = F(); amp = F();
    spark = F(); twS = F();
    sa = F(); sr = F(); appearT = F(); delay = F(); dur = F(); curve = F();
    dOut = F(); durOut = F(); exT = F(); exD = F(); exX = F(); exY = F();
    bucket = new Uint8Array(N);
    partKind = new Uint8Array(N);

    const heartPts = sampleHeart(nHeart);

    for (let n = 0; n < N; n++) {
      const dust = n < nDust;
      const heartI = n - nDust - nFace;
      const nameI = n - nDust - nFace - nHeart;
      if (n >= nDust + nFace + nHeart) {
        partKind[n] = PK_NAME;
        const p = namePts[nameI];
        hu[n] = p[0]; hv[n] = p[1];
        alpha0[n] = 0.82 + rnd() * 0.18;
        dia[n] = 1.9 + rnd() * 1.6;
        bucket[n] = clamp(5 + ((rnd() * 2) | 0), 0, BUCKETS - 1);
        amp[n] = 0.15 + rnd() * 0.35;
        spark[n] = rnd() < 0.12 ? 0.6 + rnd() * 1.2 : 0;
      } else if (n >= nDust + nFace) {
        partKind[n] = PK_HEART;
        const p = heartPts[heartI];
        hu[n] = p[0]; hv[n] = p[1];
        alpha0[n] = 0.65 + rnd() * 0.35;
        dia[n] = 1.7 + rnd() * 1.6;
        bucket[n] = clamp(Math.round(4 + rnd() * 3), 0, BUCKETS - 1);
        amp[n] = 0.18 + rnd() * 0.4;
        spark[n] = rnd() < 0.14 ? 0.7 + rnd() * 1.3 : 0;
      } else if (dust) {
        partKind[n] = PK_FACE;
        // a few scattered particles around the portrait
        const a = rnd() * TAU, r = 0.38 + Math.pow(rnd(), 0.7) * 0.55;
        hu[n] = 0.52 + Math.cos(a) * r * 0.95;
        hv[n] = 0.50 + Math.sin(a) * r * 0.80;
        alpha0[n] = 0.22 + rnd() * 0.4;
        dia[n] = 1.4 + rnd() * 2.2;
        bucket[n] = (rnd() * 5) | 0;
        amp[n] = 4 + rnd() * 9;
      } else {
        partKind[n] = PK_FACE;
        // importance sampling: random, irregular positions weighted by density
        const target = rnd() * total;
        let lo = 0, hi = SW * SH - 1;
        while (lo < hi) { const mid = (lo + hi) >> 1; if (cdf[mid] < target) lo = mid + 1; else hi = mid; }
        const x = lo % SW, y = (lo / SW) | 0;
        hu[n] = (x + rnd()) / SW;
        hv[n] = (y + rnd()) / SH;
        const t = tone[lo];
        alpha0[n] = clamp((0.42 + 0.6 * t) * (0.85 + rnd() * 0.4));
        const big = rnd();
        dia[n] = 1.6 + 0.8 * big * big * big + (rnd() < 0.006 ? 2 + rnd() * 2 : 0);
        bucket[n] = clamp(Math.round(Math.pow(t, 1.5) * (BUCKETS - 1) + (rnd() - 0.5) * 1.6), 0, BUCKETS - 1);
        amp[n] = 0.2 + rnd() * 0.5;
      }
      ph[n] = rnd() * TAU;
      fq[n] = 0.25 + rnd() * 0.55;
      twS[n] = 0.8 + rnd() * 2.6;
      if (partKind[n] === PK_FACE) spark[n] = rnd() < 0.08 ? 0.5 + rnd() * 1.4 : 0;
    }
    decorFrom = nDust + nFace;
    for (let n = 0; n < N; n++) retime(n);
    built = true;
    layout();
  }

  function sampleHeart(count) {
    const pts = [];
    while (pts.length < count) {
      const x = (rnd() * 2.4 - 1.2);
      const y = (rnd() * 2.4 - 1.2);
      const a = x * x + y * y - 1;
      if (a * a * a - x * x * y * y * y <= 0) {
        pts.push([0.5 + x * 0.36 + (rnd() - 0.5) * 0.02, 0.5 - y * 0.36 + (rnd() - 0.5) * 0.02]);
      }
    }
    return pts;
  }

  function sampleNamePoints(text, target) {
    const pad = 16;
    const c = document.createElement('canvas');
    const x = c.getContext('2d');
    x.font = NAME_FONT;
    const w = Math.ceil(x.measureText(text).width) + pad * 2;
    const h = Math.ceil(NAME_FONT_PX * 1.35) + pad * 2;
    c.width = w; c.height = h;
    x.font = NAME_FONT;
    x.textAlign = 'center';
    x.textBaseline = 'middle';
    x.fillStyle = '#fff';
    x.fillText(text, w / 2, h / 2 + 2);
    const px = x.getImageData(0, 0, w, h).data;
    const cells = [];
    for (let yy = 0; yy < h; yy++) {
      for (let xx = 0; xx < w; xx++) {
        const i = (yy * w + xx) * 4;
        if (px[i + 3] > 140) cells.push([xx, yy]);
      }
    }
    if (!cells.length) return { points: [[0.5, 0.5]], aspect: 2.5 };
    const pts = [];
    for (let n = 0; n < target; n++) {
      const cell = cells[(rnd() * cells.length) | 0];
      pts.push([(cell[0] + rnd()) / w, (cell[1] + rnd()) / h]);
    }
    return { points: pts, aspect: w / h };
  }

  function boxBlur(src, w, h, r) {
    const tmp = new Float32Array(w * h), out = new Float32Array(w * h), n = 2 * r + 1;
    for (let y = 0; y < h; y++) {
      let sum = 0;
      for (let x = -r; x <= r; x++) sum += src[y * w + Math.min(w - 1, Math.max(0, x))];
      for (let x = 0; x < w; x++) {
        tmp[y * w + x] = sum / n;
        sum += src[y * w + Math.min(w - 1, x + r + 1)] - src[y * w + Math.max(0, x - r)];
      }
    }
    for (let x = 0; x < w; x++) {
      let sum = 0;
      for (let y = -r; y <= r; y++) sum += tmp[Math.min(h - 1, Math.max(0, y)) * w + x];
      for (let y = 0; y < h; y++) {
        out[y * w + x] = sum / n;
        sum += tmp[Math.min(h - 1, y + r + 1) * w + x] - tmp[Math.max(0, y - r) * w + x];
      }
    }
    return out;
  }

  /* per-particle timing / scatter start (re-rolled every loop) */
  function retime(n) {
    sa[n] = rnd() * TAU;
    sr[n] = 0.25 + Math.sqrt(rnd()) * 0.7;
    appearT[n] = rnd() * APPEAR_MAX;
    dOut[n] = rnd() * 0.85;
    durOut[n] = 1.35 + rnd() * 0.85;
    exT[n] = -1;

    if (partKind[n] === PK_HEART || partKind[n] === PK_NAME) {
      const settle = FORMED_AT - GATHER_AT;
      delay[n] = 0.2 + rnd() * (settle * 0.5);
      dur[n] = settle * 0.45 + rnd() * (settle * 0.4);
      curve[n] = (rnd() - 0.5) * 0.3;
      return;
    }

    const d = clamp(Math.hypot(hu[n] - 0.5, hv[n] - 0.5) / 0.7);
    delay[n] = (0.45 * d + 0.55 * rnd()) * 1.5;
    dur[n] = 1.35 + rnd() * 0.9;
    curve[n] = (rnd() - 0.5) * 0.5;
  }

  /* ---------- layout / resize ---------- */
  function layout() {
    DPR = Math.min(window.devicePixelRatio || 1, 2);
    W = innerWidth; H = innerHeight;
    canvas.width = Math.round(W * DPR);
    canvas.height = Math.round(H * DPR);
    ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
    M = Math.max(W, H);
    if (!built) return;
    const hasDecor = built && partKind && N > 0 && partKind[N - 1] >= PK_HEART;
    const decorReserve = hasDecor ? (isSmallLayout() ? 88 : 102) : 0;
    size = H > W
      ? Math.min(W * 1.22, (H * 0.86 - decorReserve) / aspect)
      : Math.min((H * 0.98 - decorReserve) / aspect, W * 0.9);
    sizeH = size * aspect;
    ox = W / 2 - 0.50 * size;
    oy = H / 2 - (0.50 * sizeH + (hasDecor ? decorReserve * 0.35 : 0));
    k = clamp(size / 520, 0.7, 1.5);

    const rowGap = 10 * k;
    const heartD = Math.min(72 * k, Math.max(48 * k, decorReserve * 0.58 * k));
    const heartW = heartD * 1.12;
    const nameH = heartD * 0.78;
    const nameW = nameH * nameAspect;
    const between = 12 * k;
    const rowW = Math.min(W * 0.94, heartW + between + nameW);
    const scale = rowW < heartW + between + nameW ? rowW / (heartW + between + nameW) : 1;
    const heartWs = heartW * scale;
    const heartDs = heartD * scale;
    const nameHs = nameH * scale;
    const nameWs = nameW * scale;
    const betweens = between * scale;
    const rowLeft = W / 2 - (heartWs + betweens + nameWs) / 2;
    const rowCy = oy + sizeH + rowGap + heartDs * 0.5;
    const heartCx = rowLeft + heartWs * 0.5;
    const nameOx = rowLeft + heartWs + betweens;

    for (let n = 0; n < N; n++) {
      if (partKind[n] === PK_HEART) {
        hx[n] = heartCx + (hu[n] - 0.5) * heartWs;
        hy[n] = rowCy + (hv[n] - 0.5) * heartDs;
      } else if (partKind[n] === PK_NAME) {
        hx[n] = nameOx + hu[n] * nameWs;
        hy[n] = rowCy - nameHs * 0.5 + hv[n] * nameHs;
      } else {
        hx[n] = ox + hu[n] * size;
        hy[n] = oy + hv[n] * sizeH;
      }
    }
  }

  function isSmallLayout() {
    return Math.min(innerWidth, innerHeight) < 600 || innerWidth * innerHeight < 520000;
  }
  let rt; addEventListener('resize', () => { clearTimeout(rt); rt = setTimeout(layout, 80); });

  /* ---------- animation ---------- */
  function frame(now) {
    requestAnimationFrame(frame);
    let dt = (now - last) / 1000; last = now;
    if (!(dt > 0)) return;
    dt = Math.min(dt, 0.05);
    clock += dt;
    if (!reduceMotion) T += dt;
    else T = Math.max(T, FORMED_AT + 1);

    if (T > CYCLE_END) { T = 0; for (let n = 0; n < N; n++) retime(n); }

    // adaptive quality: keep the loop smooth on slower devices
    frames++; frameSum += dt;
    if (frames === 90) {
      const avg = frameSum / frames;
      if (avg > 0.026 && drawN > N * 0.35) drawN = (drawN * 0.82) | 0;
      else if (avg < 0.0185 && drawN < N) drawN = Math.min(N, (drawN * 1.06 + 1) | 0);
      frames = 0; frameSum = 0;
    }

    // some particles briefly drift away and return home
    const formed = T > FORMED_AT && T < DISSOLVE_AT - 1.5;
    if (formed && !reduceMotion) {
      exAcc += dt * N * 0.012;
      while (exAcc >= 1) {
        exAcc -= 1;
        const i = (rnd() * decorFrom) | 0;
        if (exT[i] < 0) {
          const a = rnd() * TAU, d = (28 + rnd() * 95) * k;
          exT[i] = clock; exD[i] = 2.4 + rnd() * 2.4;
          exX[i] = Math.cos(a) * d; exY[i] = Math.sin(a) * d;
        }
      }
    }

    draw();
  }

  function drawOneParticle(i, cx, cy, still, dissolving) {
    const a = clamp((T - appearT[i]) / 0.65);
    if (a <= 0) return;

    const f = easeIO((T - GATHER_AT - delay[i]) / dur[i]);
    const scx = cx + Math.cos(sa[i]) * sr[i] * M * 0.6;
    const scy = cy + Math.sin(sa[i]) * sr[i] * M * 0.6;
    const dx = hx[i] - scx, dy = hy[i] - scy;
    const sw = Math.sin(Math.PI * f) * curve[i];
    let x = scx + dx * f - dy * sw;
    let y = scy + dy * f + dx * sw;

    const formed = f >= 0.98 || T >= FORMED_AT;
    const wobble = partKind[i] === PK_FACE || formed;
    if (!still && wobble) {
      const drift = partKind[i] >= PK_HEART ? f * 0.55 : f;
      x += Math.sin(clock * fq[i] + ph[i]) * amp[i] * drift * k;
      y += Math.cos(clock * fq[i] * 0.83 + ph[i] * 1.7) * amp[i] * drift * k;
    }

    let al = alpha0[i] * a;
    let d = dia[i] * k;

    if (partKind[i] === PK_FACE && exT[i] >= 0) {
      const q = (clock - exT[i]) / exD[i];
      if (q >= 1) exT[i] = -1;
      else { let w = Math.sin(Math.PI * q); w = w * w * (3 - 2 * w); x += exX[i] * w; y += exY[i] * w; }
    }

    if (dissolving) {
      const g = clamp((T - DISSOLVE_AT - dOut[i]) / durOut[i]);
      const g2 = g * g;
      x += Math.cos(sa[i]) * g2 * M * 0.45;
      y += Math.sin(sa[i]) * g2 * M * 0.45;
      al *= 1 - g;
    }

    let tw = 0.8 + 0.2 * Math.sin(clock * twS[i] + ph[i]);
    if (spark[i] > 0 && !still) {
      const s = Math.sin(clock * spark[i] + ph[i] * 3);
      if (s > 0.9) { const p = (s - 0.9) * 10; tw += p * p * 1.3; d *= 1 + p * p * 0.9; }
    }
    al *= tw;
    if (al < 0.02) return;

    ctx.globalAlpha = al > 1 ? 1 : al;
    ctx.drawImage(sprites[bucket[i]], x - d * 0.5, y - d * 0.5, d, d);
  }

  function draw() {
    ctx.globalCompositeOperation = 'source-over';
    ctx.globalAlpha = 1;
    ctx.fillStyle = '#000';
    ctx.fillRect(0, 0, W, H);
    ctx.globalCompositeOperation = 'lighter';

    const cx = W / 2, cy = H / 2, still = reduceMotion;
    const dissolving = T > DISSOLVE_AT;

    const faceDrawEnd = Math.min(drawN, decorFrom);
    for (let pass = 0; pass < 2; pass++) {
      const i0 = pass === 0 ? 0 : decorFrom;
      const i1 = pass === 0 ? faceDrawEnd : N;
      for (let i = i0; i < i1; i++) {
        drawOneParticle(i, cx, cy, still, dissolving);
      }
    }
    ctx.globalAlpha = 1;
  }

  /* ---------- load photograph ---------- */
  const img = new Image();
  img.onload = () => {
    const start = () => {
      try { build(img); } catch (err) { console.error('Could not sample the portrait image.', err); return; }
      last = performance.now();
      requestAnimationFrame(frame);
    };
    if (document.fonts && document.fonts.load) {
      document.fonts.load(NAME_FONT).then(start).catch(start);
    } else start();
  };
  img.onerror = () => console.error('Portrait image failed to load.');
  img.src = window.PORTRAIT_DATA || 'portrait.jpg';
  layout();
})();

/* Discourage casual save / inspect (cannot fully block on a public website) */
(function () {
  document.addEventListener('contextmenu', (e) => e.preventDefault());
  document.addEventListener('dragstart', (e) => e.preventDefault());
  document.addEventListener('keydown', (e) => {
    const k = e.key.toLowerCase();
    if (k === 'f12') e.preventDefault();
    if (e.ctrlKey && e.shiftKey && (k === 'i' || k === 'j' || k === 'c')) e.preventDefault();
    if (e.ctrlKey && !e.shiftKey && k === 'u') e.preventDefault();
    if (e.metaKey && e.altKey && k === 'i') e.preventDefault();
  });
})();

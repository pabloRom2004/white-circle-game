"use strict";

// Each stream follows a Bézier curve in viewport coordinates. Its clouds have
// independent centers, lengths, widths, grain counts and maximum grain sizes.
const dustStreams = [
  {
    curve: [-.08, .39, .24, .025, .72, -.005, 1.08, .48],
    clouds: [[.23, .143, 12, 14600, 1.15], [.53, .095, 21, 1450, 3.9], [.82, .123, 2.8, 3200, .90]]
  },
  {
    curve: [.04, .75, .32, 1.03, .78, .97, 1.06, .55],
    clouds: [[.16, .089, 14, 850, 3.1], [.43, .106, 4.2, 2900, 1.0], [.76, .095, 11, 8100, 1.18]]
  },
  {
    curve: [-.055, .49, .08, .53, .13, .70, .075, .98],
    clouds: [[.36, .15, 5, 2450, .91], [.68, .10, 17, 460, 2.6]]
  }
];
const dustTones = ["#303030", "#515151", "#848484", "#bcbcbc", "#f0f0f0"];
const moteSprites = dustTones.map(tone => {
  const sprite = document.createElement("canvas");
  sprite.width = sprite.height = 24;
  const brush = sprite.getContext("2d");
  const ink = brush.createRadialGradient(12, 12, 0, 12, 12, 12);
  ink.addColorStop(0, tone); ink.addColorStop(.52, tone); ink.addColorStop(1, tone + "00");
  brush.fillStyle = ink; brush.fillRect(0, 0, 24, 24);
  return sprite;
});
const dustPointer = { active: false, x: 0, y: 0 };
let dustBands = [], windX, windY, flowX, flowY, windCols, windRows, windCell;
let dustTime = 0, lastDustDraw = 0;

function makeNebula() {
  const { w, h, scale } = world;
  windCell = 18 * scale + 7;
  windCols = Math.ceil(w / windCell) + 2;
  windRows = Math.ceil(h / windCell) + 2;
  windX = new Float32Array(windCols * windRows);
  windY = new Float32Array(windCols * windRows);
  flowX = new Float32Array(windCols * windRows);
  flowY = new Float32Array(windCols * windRows);
  dustPointer.active = false; lastDustDraw = dustTime;
  dustBands = dustTones.map(() => []);
  const density = clamp(w * h / 860000, .56, 1.65);
  const grainScale = clamp(scale, .72, 1.4);
  function grain(x, y, size, shade) {
    if (x < 0 || y < 0 || x >= w || y >= h) return;
    const clearance = Math.hypot((x - core.x) / Math.max(74, core.radius * 1.85),
      (y - core.y - 8) / (core.radius * 1.58 + 28));
    if (clearance < 1 || Math.random() > (clearance - 1) * 1.8) return;
    const gx = x / windCell, gy = y / windCell, ix = Math.floor(gx), iy = Math.floor(gy);
    dustBands[shade].push({ x, y, size: size * grainScale, cell: iy * windCols + ix, ux: gx - ix, uy: gy - iy,
      drift: rand(.82, 1.18), pushX: 0, pushY: 0 });
  }
  for (const { curve, clouds } of dustStreams) {
    const [x0, y0, x1, y1, x2, y2, x3, y3] = curve;
    const phase = rand(0, TAU);
    for (const [center, length, width, count, maxSize] of clouds) {
      const peak = center + rand(-.026, .026);
      for (let i = 0; i < count * density; i++) {
        const t = peak + norm() * length;
        if (t < 0 || t > 1) continue;
        const u = 1 - t, a = u * u, b = 2 * u * t, c = t * t;
        const x = w * (u * a * x0 + 3 * a * t * x1 + 3 * u * c * x2 + t * c * x3);
        const y = h * (u * a * y0 + 3 * a * t * y1 + 3 * u * c * y2 + t * c * y3);
        const dx = w * (a * (x1 - x0) + b * (x2 - x1) + c * (x3 - x2));
        const dy = h * (a * (y1 - y0) + b * (y2 - y1) + c * (y3 - y2));
        const fringe = Math.random() < .15;
        const spread = width * (1 + .26 * Math.sin(17 * t + phase)) * (fringe ? 2.3 : 1);
        const across = (norm() * spread + 3 * Math.sin(24 * t + phase)) * scale / Math.hypot(dx, dy);
        const size = maxSize * rand(.34, 1);
        const shade = Math.floor(fringe ? rand(0, 3) : Math.random() ** 1.3 * dustTones.length);
        grain(x - dy * across, y + dx * across, size, shade);
      }
    }
  }
  // Fine interstellar dust leaves quiet space between the brighter pockets.
  for (let i = 0; i < 750 * density; i++) grain(Math.random() * w, Math.random() * h, rand(.35, .9), Math.floor(rand(0, 3)));
}

function updateWind(dt) {
  dustTime += dt;
  const decay = Math.exp(-2.2 * dt);
  for (let i = 0; i < windX.length; i++) { windX[i] *= decay; windY[i] *= decay; }
  const reach = 33 * world.scale + 10;
  for (const a of agents) {
    const speed = Math.hypot(a.vx, a.vy);
    if (speed < 3) continue;
    const col = Math.floor(a.x / windCell), row = Math.floor(a.y / windCell);
    for (let j = Math.max(0, row - 2); j <= Math.min(windRows - 1, row + 2); j++) {
      for (let i = Math.max(0, col - 2); i <= Math.min(windCols - 1, col + 2); i++) {
        const dx = i * windCell - a.x, dy = j * windCell - a.y;
        const d = Math.hypot(dx, dy);
        if (d >= reach) continue;
        const f = (1 - d / reach) * dt * Math.min(speed, 145) * (reducedMotion.matches ? .12 : .52);
        const k = j * windCols + i;
        windX[k] = clamp(windX[k] + f * (.65 * dx / Math.max(1, d) + .35 * a.vx / speed), -8, 8);
        windY[k] = clamp(windY[k] + f * (.65 * dy / Math.max(1, d) + .35 * a.vy / speed), -8, 8);
      }
    }
  }
}

// Sample slow currents once per grid cell. Nearby grains travel together while
// their slightly different drift factors let the filaments shift and loosen.
function updateDustFlow() {
  const scale = world.scale, t = dustTime;
  const amplitude = scale * (reducedMotion.matches ? 1.6 : 11);
  for (let row = 0; row < windRows; row++) {
    const y = row * windCell / (83 * scale);
    for (let col = 0; col < windCols; col++) {
      const i = row * windCols + col, x = col * windCell / (96 * scale);
      flowX[i] = windX[i] + amplitude * (Math.sin(y + t * .44) + .42 * Math.sin(x * .7 - y * .5 - t * .61));
      flowY[i] = windY[i] + amplitude * (.85 * Math.cos(x - t * .38) + .48 * Math.sin(y * .8 + x * .4 + t * .54));
    }
  }
}

function drawNebula() {
  dustCtx.clearRect(0, 0, world.w, world.h);
  updateDustFlow();
  const dt = dustTime - lastDustDraw;
  lastDustDraw = dustTime;
  const respond = 1 - Math.exp(-18 * dt), settle = 1 - Math.exp(-6 * dt);
  const reach = 58 * world.scale + 14, reach2 = reach * reach;
  const moteThreshold = 1.45 * clamp(world.scale, .72, 1.4);
  for (let shade = 0; shade < dustBands.length; shade++) {
    dustCtx.fillStyle = dustTones[shade];
    for (const g of dustBands[shade]) {
      const i = g.cell, j = i + windCols, ux = g.ux, uy = g.uy;
      const dx = (flowX[i] * (1 - ux) + flowX[i + 1] * ux) * (1 - uy) + (flowX[j] * (1 - ux) + flowX[j + 1] * ux) * uy;
      const dy = (flowY[i] * (1 - ux) + flowY[i + 1] * ux) * (1 - uy) + (flowY[j] * (1 - ux) + flowY[j + 1] * ux) * uy;
      const x = g.x + dx * g.drift, y = g.y + dy * g.drift;
      const rx = x - dustPointer.x, ry = y - dustPointer.y, d2 = rx * rx + ry * ry;
      if (dustPointer.active && d2 < reach2) {
        const d = Math.sqrt(d2);
        // Bounded displacement: leaving the brush immediately ends the outward push.
        const push = .58 * (reach - d) * (1 - d / reach);
        g.pushX += ((d > .001 ? rx / d : 1) * push - g.pushX) * respond;
        g.pushY += ((d > .001 ? ry / d : 0) * push - g.pushY) * respond;
      } else {
        g.pushX *= 1 - settle; g.pushY *= 1 - settle;
      }
      const px = x + g.pushX, py = y + g.pushY;
      if (g.size > moteThreshold) {
        dustCtx.drawImage(moteSprites[shade], px - g.size / 2, py - g.size / 2, g.size, g.size);
      } else {
        dustCtx.fillRect(px, py, g.size, g.size);
      }
    }
  }
}

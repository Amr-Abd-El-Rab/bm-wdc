/* New home: chiller CH-WC-01 in 3D, standing on its steel platform. Needs three.js r128 (three.min.js beside this file).
   chiller3d(box) draws inside the given box and returns a function that stops it. */
window.chiller3d = (() => {
'use strict';
return root => {
const canvas = root.querySelector('canvas');

/* ------------------------------------------------------------------ numbers
   Metres. x runs along the chiller (0 = pump end, 13.475 = electrical panel end),
   z across it (+z = pipe side), y up from the roof slab. */
const DECK = .90, BASE = DECK + .115, HW = 1.175, LB = 12.89, LEN = 13.475;
const SILL = BASE + .153, RAIL0 = BASE + .96, RAIL1 = BASE + 1.14, TOP = BASE + 2.5125;
const CONN = 1.539, HIGH = 3.137, PR = .1345;               // connection level, overhead level, clad pipe radius
const SX = 2.82, RX = 6.264, SZ = HW + 1.08, RZ = HW + 1.627; // supply and return risers
const PX0 = -1.45, PX1 = 14.95, PZ0 = -2.12, PZ1 = 3.75;      // steel platform edges
const STZ = 2.72, STW = 1.0;                                  // stairs: centre line and width
const CUT = -2.35;                                            // where the overhead pipes are cut off
const fanX = i => .72 + 1.27 * i, fanZ = [-.534, .534];

/* ------------------------------------------------------------- small vectors */
const add = (a, b, k = 1) => [a[0] + b[0] * k, a[1] + b[1] * k, a[2] + b[2] * k];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const mul = (a, k) => [a[0] * k, a[1] * k, a[2] * k];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const unit = a => mul(a, 1 / (Math.hypot(...a) || 1));
const basis = d => { const A = unit(cross(Math.abs(d[1]) < .9 ? [0, 1, 0] : [1, 0, 0], d)); return [A, cross(d, A)]; };

/* ------------------------------------------------------------ mesh builder
   Every part goes into a bin per material, so the whole model is a few draw calls. */
const bins = {};
let F = null;                                                 // local frame: [origin, x axis, y axis, z axis]
const inFrame = (o, x, y, fn) => { const keep = F; F = [o, unit(x), unit(y), cross(unit(x), unit(y))]; fn(); F = keep; };
const pt = p => F ? add(add(add(F[0], F[1], p[0]), F[2], p[1]), F[3], p[2]) : p;
const nv = n => F ? add(add(mul(F[1], n[0]), F[2], n[1]), F[3], n[2]) : n;
const flat = (p, n) => Math.abs(n[1]) > .7 ? [p[0], p[2]] : Math.abs(n[0]) > .7 ? [p[2], p[1]] : [p[0], p[1]];

function quad(m, a, b, c, d, n, uv) {
  const N = Array.isArray(n[0]) ? n : [n, n, n, n], g = bins[m] || (bins[m] = { p: [], n: [], u: [] });
  const P = [a, b, c, d], U = uv || P.map((p, i) => flat(p, N[i]));
  const mid = add(add(N[0], N[1]), add(N[2], N[3]));
  const face = cross(add(c, a, -1), add(d, b, -1));
  const order = dot(face, mid) >= 0 ? [0, 1, 2, 0, 2, 3] : [0, 2, 1, 0, 3, 2];
  for (const i of order) { g.p.push(...pt(P[i])); g.n.push(...nv(N[i])); g.u.push(...U[i]); }
}

function box(m, x0, x1, y0, y1, z0, z1, c = .006) {           // box with small chamfers, so edges catch the light
  const X = [x0, x1], Y = [y0, y1], Z = [z0, z1], s = [1, -1], g = i => i ? 1 : -1;
  const P = (i, j, k, ax) => [X[i] + (ax === 0 ? 0 : s[i] * c), Y[j] + (ax === 1 ? 0 : s[j] * c), Z[k] + (ax === 2 ? 0 : s[k] * c)];
  for (const i of [0, 1]) {
    quad(m, P(i, 0, 0, 0), P(i, 1, 0, 0), P(i, 1, 1, 0), P(i, 0, 1, 0), [g(i), 0, 0]);
    quad(m, P(0, i, 0, 1), P(1, i, 0, 1), P(1, i, 1, 1), P(0, i, 1, 1), [0, g(i), 0]);
    quad(m, P(0, 0, i, 2), P(1, 0, i, 2), P(1, 1, i, 2), P(0, 1, i, 2), [0, 0, g(i)]);
    if (c) for (const j of [0, 1]) {
      quad(m, P(i, j, 0, 0), P(i, j, 1, 0), P(i, j, 1, 1), P(i, j, 0, 1), unit([g(i), g(j), 0]));
      quad(m, P(i, 0, j, 0), P(i, 1, j, 0), P(i, 1, j, 2), P(i, 0, j, 2), unit([g(i), 0, g(j)]));
      quad(m, P(0, i, j, 1), P(1, i, j, 1), P(1, i, j, 2), P(0, i, j, 2), unit([0, g(i), g(j)]));
    }
  }
}

function turn(m, o, dir, prof, seg = 20, smooth = false) {    // profile [distance along axis, radius] turned round an axis
  const d = unit(dir), [A, B] = basis(d), k = prof.length - 1, fn = [];
  for (let i = 0; i < k; i++) { const ds = prof[i + 1][0] - prof[i][0], dr = prof[i + 1][1] - prof[i][1], l = Math.hypot(ds, dr) || 1; fn.push([ds / l, -dr / l]); }
  const nn = (i, s) => { if (!smooth) return fn[s]; const a = fn[Math.max(0, i - 1)], b = fn[Math.min(k - 1, i)], r = a[0] + b[0], x = a[1] + b[1], l = Math.hypot(r, x) || 1; return [r / l, x / l]; };
  const E = [...Array(seg + 1)].map((_, j) => { const t = j / seg * 2 * Math.PI; return add(mul(A, Math.cos(t)), B, Math.sin(t)); });
  for (let j = 0; j < seg; j++) for (let i = 0; i < k; i++) {
    const P = (e, q) => add(add(o, d, prof[q][0]), e, prof[q][1]), N = (e, n) => add(mul(e, n[0]), d, n[1]), n0 = nn(i, i), n1 = nn(i + 1, i);
    quad(m, P(E[j], i), P(E[j + 1], i), P(E[j + 1], i + 1), P(E[j], i + 1), [N(E[j], n0), N(E[j + 1], n0), N(E[j + 1], n1), N(E[j], n1)],
      [[j / seg, prof[i][0]], [(j + 1) / seg, prof[i][0]], [(j + 1) / seg, prof[i + 1][0]], [j / seg, prof[i + 1][0]]]);
  }
}
const cyl = (m, a, b, r, seg = 14, r2 = r) => { const d = add(b, a, -1), l = Math.hypot(...d); turn(m, a, d, [[0, 0], [0, r], [l, r2], [l, 0]], seg); };
const torus = (m, o, dir, R, r, seg = 28, k = 8) => turn(m, o, dir, [...Array(k + 1)].map((_, i) => { const t = i / k * 2 * Math.PI; return [-Math.sin(t) * r, R + Math.cos(t) * r]; }).reverse(), seg, true);

function pipe(m, pts, r, { seg = 28, v0 = 0, us = 1, vs = 1 } = {}) {  // tube with mitred joints, like real cladding elbows
  const D = []; for (let i = 0; i < pts.length - 1; i++) D.push(unit(add(pts[i + 1], pts[i], -1)));
  let A, B, v = v0;
  D.forEach((d, i) => {
    if (!i) [A, B] = basis(d);
    else { const q = new THREE.Quaternion().setFromUnitVectors(new THREE.Vector3(...D[i - 1]), new THREE.Vector3(...d)); A = new THREE.Vector3(...A).applyQuaternion(q).toArray(); B = new THREE.Vector3(...B).applyQuaternion(q).toArray(); }
    const n0 = i ? unit(add(D[i - 1], d)) : d, n1 = i < D.length - 1 ? unit(add(d, D[i + 1])) : d, len = Math.hypot(...add(pts[i + 1], pts[i], -1));
    const E = [...Array(seg + 1)].map((_, j) => { const t = j / seg * 2 * Math.PI; return add(mul(A, Math.cos(t)), B, Math.sin(t)); });
    const end = (P, n, e) => { const s = -dot(e, n) * r / dot(d, n); return [add(add(P, e, r), d, s), s]; };
    for (let j = 0; j < seg; j++) {
      const [a, sa] = end(pts[i], n0, E[j]), [b, sb] = end(pts[i], n0, E[j + 1]), [c, sc] = end(pts[i + 1], n1, E[j + 1]), [e, se] = end(pts[i + 1], n1, E[j]);
      quad(m, a, b, c, e, [E[j], E[j + 1], E[j + 1], E[j]], [[j / seg * us, (v + sa) / vs], [(j + 1) / seg * us, (v + sb) / vs], [(j + 1) / seg * us, (v + len + sc) / vs], [j / seg * us, (v + len + se) / vs]]);
    }
    v += len;
  });
  return v;
}
function route(p, R = .229, g = 5) {                          // corner points -> centre line with bends of g pieces
  const out = [p[0]];
  for (let i = 1; i < p.length - 1; i++) {
    const a = unit(add(p[i], p[i - 1], -1)), b = unit(add(p[i + 1], p[i], -1)), ang = Math.acos(Math.min(1, dot(a, b)));
    const s = add(p[i], a, -R * Math.tan(ang / 2)), w = unit(add(b, a, -dot(a, b))), c = add(s, w, R), Rc = R / Math.cos(ang / 2 / g);
    for (let j = 0; j < g; j++) { const t = (j + .5) * ang / g; out.push(add(add(c, w, -Math.cos(t) * Rc), a, Math.sin(t) * Rc)); }
  }
  out.push(p[p.length - 1]); return out;
}
const bead = (m, P, d, r = PR) => turn(m, add(P, unit(d), -.016), d, [[0, r - .001], [.008, r + .005], [.024, r + .005], [.032, r - .001]], 28, true);
function clad(m, arrows, p, v0 = 0, R) {                      // painted cladding, joint beads and the moving arrows on top
  const c = route(p, R);
  const v = pipe(m, c, PR, { v0 });
  if (arrows) pipe(arrows, c, PR + .0035, { v0, us: 3, vs: .82 });
  for (let i = 0; i < c.length - 1; i++) {
    const d = add(c[i + 1], c[i], -1), l = Math.hypot(...d);
    if (i) bead(m, c[i], add(unit(d), unit(add(c[i], c[i - 1], -1))), PR);
    for (let s = 1.15; s < l - .35; s += 1.15) bead(m, add(c[i], unit(d), s), d);
  }
  return v;
}
const collar = (m, P, d) => turn(m, P, d, [[0, .088], [.045, PR]], 28);  // closes the cladding at a flange

/* ------------------------------------------------------------- pipe fittings
   Drawn in a local frame: x along the pipe, y up. */
function flange(x, t = .024) {
  turn('zinc', [x, 0, 0], [1, 0, 0], [[0, .07], [0, .1425], [t, .1425], [t, .07]], 28);
}
function bolts(x0, x1) { for (let i = 0; i < 8; i++) { const a = (i + .5) / 8 * 2 * Math.PI; cyl('zinc', [x0, .12 * Math.cos(a), .12 * Math.sin(a)], [x1, .12 * Math.cos(a), .12 * Math.sin(a)], .013, 6); } }
function butterfly(side = 1) {
  flange(-.056); flange(.032); bolts(-.078, .078);
  turn('dark', [-.03, 0, 0], [1, 0, 0], [[0, .07], [0, .148], [.06, .148], [.06, .07]], 28);
  cyl('dark', [0, .14, 0], [0, .27, 0], .032);
  box('dark', -.055, .055, .255, .355, -.055, .065, .012);
  cyl('zinc', [0, .305, .05 * side], [0, .305, .20 * side], .012, 8);
  torus('dark', [0, .305, .20 * side], [0, 0, 1], .135, .011, 32, 8);
  for (let i = 0; i < 3; i++) { const a = i / 3 * 2 * Math.PI + .5; cyl('dark', [0, .305, .20 * side], [.135 * Math.cos(a), .305 + .135 * Math.sin(a), .20 * side], .008, 6); }
}
function flowMeter() {
  flange(-.15); flange(.126); flange(-.176); flange(.152); bolts(-.2, -.1); bolts(.1, .2);
  turn('white', [-.126, 0, 0], [1, 0, 0], [[0, .1], [.03, .122], [.222, .122], [.252, .1]], 28);
  cyl('white', [0, .11, 0], [0, .24, 0], .03);
  turn('white', [0, .29, -.09], [0, 0, 1], [[0, 0], [0, .07], [.015, .078], [.165, .078], [.18, .07], [.18, 0]], 24);
  turn('dark', [0, .29, .0905], [0, 0, 1], [[0, .052], [.001, 0]], 24);
}
function flexible(l) {                                        // twin-sphere rubber connector with zinc flanges
  const b = l - .048, q = [[0, .088], [.05, .094], [.13, .112], [.22, .126], [.31, .112], [.4, .094], [.5, .086], [.6, .094], [.69, .112], [.78, .126], [.87, .112], [.95, .094], [1, .088]];
  flange(-.026); flange(0); flange(l - .024); flange(l + .002); bolts(-.05, .05); bolts(l - .05, l + .05);
  turn('rubber', [.024, 0, 0], [1, 0, 0], q.map(([s, r]) => [s * b, r]), 28, true);
  turn('zinc', [.024 + b * .5 - .008, 0, 0], [1, 0, 0], [[0, .086], [0, .094], [.016, .094], [.016, .086]], 24);
}
function dial(o, face) {                                      // gauge or thermometer on a short stem; o = point on the pipe skin
  const f = unit(face), c = add(o, f, .13);
  cyl('zinc', o, c, .009, 8);
  turn('dark', c, f, [[0, 0], [0, .05], [.03, .05], [.03, .044]], 20); turn('white', add(c, f, .026), f, [[0, .045], [.0005, 0]], 20);
  const [a] = basis(f), n = add(c, f, .0285); cyl('red', n, add(n, unit(add(a, [0, 1, 0], .7)), .034), .0032, 5);
}
function sensor(o, face) { const f = unit(face); cyl('zinc', o, add(o, f, .07), .011, 8); cyl('dark', add(o, f, .07), add(o, f, .15), .024, 12); }
function clamp(x, z, y = HIGH) {                              // band round the pipe and the block it sits on
  turn('dark', [x - .025, y, z], [1, 0, 0], [[0, PR], [0, PR + .008], [.05, PR + .008], [.05, PR]], 28);
  box('steel', x - .05, x + .05, y - PR - .10, y - PR + .012, z - .06, z + .06);
}
function drain(P) {                                           // small valve under the low elbow
  cyl('zinc', P, add(P, [0, -.09, 0]), .017, 8); box('zinc', P[0] - .024, P[0] + .024, P[1] - .15, P[1] - .085, P[2] - .024, P[2] + .024, .006);
  box('red', P[0] - .008, P[0] + .10, P[1] - .112, P[1] - .10, P[2] - .009, P[2] + .009, .002); cyl('zinc', add(P, [0, -.15, 0]), add(P, [0, -.20, 0]), .014, 8);
}

/* ------------------------------------------------------------------ roof */
box('roof', -2.75, 16.95, -.24, 0, -3.05, 4.75, .012);

/* -------------------------------------------------- steel platform, +0.90 m */
function beamX(z, x0, x1, top = DECK - .03, d = .45, b = .2) { box('steel', x0, x1, top - .015, top, z - b / 2, z + b / 2, .002); box('steel', x0, x1, top - d, top - d + .015, z - b / 2, z + b / 2, .002); box('steel', x0, x1, top - d, top, z - .005, z + .005, 0); }
function beamZ(x, z0, z1, top = DECK - .03, d = .16, b = .082) { box('steel', x - b / 2, x + b / 2, top - .008, top, z0, z1, .001); box('steel', x - b / 2, x + b / 2, top - d, top - d + .008, z0, z1, .001); box('steel', x - .003, x + .003, top - d, top, z0, z1, 0); }
const mains = [PZ0 + .1, -1.1, 1.1, PZ1 - .1];
for (const z of mains) beamX(z, PX0, PX1);
beamZ(8.05, PZ0 + .1, PZ1 - .1, DECK - .03, .45, .2);
for (const x of [PX0 + .045, 0, 1.2, 2.4, 3.6, 4.8, 6, 7.2, 9.25, 10.45, 11.65, 12.85, 14.05, PX1 - .045]) beamZ(x, PZ0 + .1, PZ1 - .1);
for (const z of mains) for (const x of [-1.15, 2.65, 5.35, 8.05, 11.25, 14.6]) {
  box('conc', x - .21, x + .21, 0, .10, z - .21, z + .21, .01); box('steel', x - .16, x + .16, .10, .118, z - .16, z + .16, .002);
  box('steel', x - .1, x + .1, .118, DECK - .48, z - .1, z - .088, .001); box('steel', x - .1, x + .1, .118, DECK - .48, z + .088, z + .1, .001); box('steel', x - .004, x + .004, .118, DECK - .48, z - .09, z + .09, 0);
}
box('grate', PX0, PX1, DECK - .03, DECK, PZ0, PZ1, .002);
const SZ0 = STZ - STW / 2, SZ1 = STZ + STW / 2;
box('steel', PX0 - .006, PX1, DECK - .02, DECK + .1, PZ0 - .008, PZ0, .001); box('steel', PX0 - .006, PX1, DECK - .02, DECK + .1, PZ1, PZ1 + .008, .001);
box('steel', PX0 - .008, PX0, DECK - .02, DECK + .1, PZ0, PZ1, .001);
box('steel', PX1, PX1 + .008, DECK - .02, DECK + .1, PZ0, SZ0 - .04, .001); box('steel', PX1, PX1 + .008, DECK - .02, DECK + .1, SZ1 + .04, PZ1, .001);

/* handrail: 0.9 m high, two lower rails, posts every 1.2 m */
function handrail(p, y0 = DECK, y1 = DECK, posts = true) {
  for (let i = 0; i < p.length - 1; i++) {
    const [a, b] = [p[i], p[i + 1]], l = Math.hypot(b[0] - a[0], b[1] - a[1]), n = Math.max(1, Math.round(l / 1.2));
    for (const [h, r] of [[.9, .024], [.6, .014], [.3, .014]]) cyl('rail', [a[0], y0 + h, a[1]], [b[0], y1 + h, b[1]], r, h === .9 ? 12 : 8);
    if (posts) for (let k = i ? 1 : 0; k <= n; k++) { const t = k / n, x = a[0] + (b[0] - a[0]) * t, z = a[1] + (b[1] - a[1]) * t, y = y0 + (y1 - y0) * t; cyl('rail', [x, y, z], [x, y + .9, z], .022, 10); box('steel', x - .045, x + .045, y, y + .01, z - .045, z + .045, .002); }
    turn('rail', [b[0], y1 + .876, b[1]], [0, 1, 0], [[0, 0], [.008, .017], [.024, .024], [.04, .017], [.048, 0]], 12, true);
  }
}
const e = .05;
handrail([[PX1 - e, SZ0 - .06], [PX1 - e, PZ0 + e], [PX0 + e, PZ0 + e], [PX0 + e, PZ1 - e], [PX1 - e, PZ1 - e], [PX1 - e, SZ1 + .06]]);

/* stairs: 5 risers of 180 mm */
const GO = .28, RISE = DECK / 5, slope = RISE / GO;
for (const z of [SZ0 - .05, SZ1 + .05]) {
  const P = [[0, DECK + .02], [1.3, .165], [1.3, 0], [.98, 0], [0, .63]].map(([x, y]) => [PX1 + .01 + x, y]);
  for (const s of [-.006, .006]) { const N = [0, 0, Math.sign(s)], V = P.map(q => [q[0], q[1], z + s]); quad('steel', V[0], V[1], V[2], V[3], N); quad('steel', V[0], V[3], V[4], V[4], N); }
  for (let i = 0; i < 5; i++) { const a = P[i], b = P[(i + 1) % 5], n = unit([b[1] - a[1], a[0] - b[0], 0]).map(v => -v); for (const w of [.03]) { const q = z > STZ ? [z - w, z + .006] : [z - .006, z + w]; quad('steel', [a[0], a[1], q[0]], [b[0], b[1], q[0]], [b[0], b[1], q[1]], [a[0], a[1], q[1]], n); quad('steel', [a[0], a[1], q[0]], [b[0], b[1], q[0]], [b[0], b[1], q[1]], [a[0], a[1], q[1]], mul(n, -1)); } }
}
for (let i = 1; i < 5; i++) {
  const y = DECK - RISE * i, x = PX1 + .01 + GO * (i - 1);
  box('grate', x, x + GO + .015, y - .03, y, SZ0 - .045, SZ1 + .045, .002);
  box('yellow', x + GO - .03, x + GO + .02, y - .032, y + .002, SZ0 - .045, SZ1 + .045, .002);
}
box('yellow', PX1 - .035, PX1 + .012, DECK - .032, DECK + .002, SZ0 - .045, SZ1 + .045, .002);
for (const z of [SZ0 - .06, SZ1 + .06]) {
  const x0 = PX1 - e, x1 = PX1 + 1.2, y1 = DECK - (x1 - x0) * slope;
  handrail([[x0, z], [x1, z]], DECK, y1, false);
  cyl('rail', [x1, .02, z], [x1, y1 + .9, z], .022, 10); const xm = (x0 + x1) / 2; cyl('rail', [xm, DECK - (xm - x0) * slope - .1, z], [xm, (DECK + y1) / 2 + .9, z], .022, 10);
}

/* ---------------------------------------------------------------- chiller */
for (const x of [1.387, 4.023, 6.574, 9.312, 12.146]) for (const z of [-1.1, 1.1]) {      // 10 vibration isolators
  box('dark', x - .09, x + .09, DECK, DECK + .014, z - .06, z + .06, .003); box('dark', x - .06, x + .06, BASE - .02, BASE, z - .05, z + .05, .003);
  for (const s of [-.035, .035]) cyl('spring', [x + s, DECK + .014, z], [x + s, BASE - .02, z], .025, 12);
}
for (const s of [-1, 1]) {
  const o = s > 0 ? HW : -HW, i = o - s * .07, za = Math.min(o, i), zb = Math.max(o, i);
  box('panel', 0, LB, BASE, SILL, za, zb, .01);                                               // base rail
  box('panel', .0, LB, RAIL0, RAIL1, za + (s > 0 ? .01 : 0), zb - (s > 0 ? 0 : .01), .008);   // rail under the coils
  for (const [a, b, t] of [[0, .15, TOP], [1.9, 2.1, RAIL0], [4.42, 4.62, RAIL0], [8.6, 8.8, RAIL0], [12.75, LB, TOP]]) box('panel', a, b, SILL - .01, t, za, zb, .008);
  for (const x of [3.59, 7.40, 9.30, 12.48]) {                                                // lifting plates
    const z0 = o, z1 = o + s * .02; box('panel', x - .155, x + .155, BASE - .01, BASE + .28, Math.min(z0, z1), Math.max(z0, z1), .012);
    for (const dx of [-.09, .09]) turn('dark', [x + dx, BASE + .22, z1], [0, 0, s], [[.0012, .016], [.0013, 0]], 12);
  }
}
for (let k = 0; k <= 10; k++) box('panel', .02 + k * 1.27, .09 + k * 1.27, BASE + .02, SILL - .02, -HW + .06, HW - .06, .004);
for (const x of [.03, LB - .1]) { box('panel', x, x + .07, RAIL0, RAIL1, -HW + .06, HW - .06, .006); box('panel', x, x + .07, TOP - .09, TOP, -HW + .06, HW - .06, .006); }

/* ten V-shaped coil modules with their end plates and the fan deck */
const vT = TOP - .045, vB = RAIL1 + .012;
for (let i = 0; i < 10; i++) {
  const x = fanX(i), a = .597, b = .165;
  for (const s of [-1, 1]) {
    const z = s * (HW - .012), uv = [[.5 - a / 1.27, 1], [.5 + a / 1.27, 1], [.5 + b / 1.27, 0], [.5 - b / 1.27, 0]];
    quad('plate', [x - a, vT, z], [x + a, vT, z], [x + b, vB, z], [x - b, vB, z], [0, 0, s], uv);
    for (const q of [-1, 1]) {                                                                // folded edge of the plate
      const n = unit([q * (vT - vB), -(a - b), 0]);
      quad('panel', [x + q * a, vT, z], [x + q * b, vB, z], [x + q * b, vB, z - s * .05], [x + q * a, vT, z - s * .05], n);
    }
  }
  for (const q of [-1, 1]) {                                                                  // the two coils of the V
    const n = unit([q * (vT - vB), -(a - b), 0]), t = .012, P = (u, z) => [x + q * (u ? a - .02 : b - .02) + n[0] * t, (u ? vT : vB) + n[1] * t, z];
    quad('coil', P(1, -HW + .06), P(0, -HW + .06), P(0, HW - .06), P(1, HW - .06), n, [[0, 1.4], [0, 0], [2.2, 0], [2.2, 1.4]]);
    for (const z of [-HW + .09, HW - .09]) cyl('dark', add(P(0, z), n, .02), add(P(1, z), n, .02), .02, 8);  // coil headers
  }
  box('panel', x - .632, x + .632, TOP - .045, TOP, -HW, HW, .008);
}
box('panel', .0, .10, TOP - .045, TOP, -HW, HW, .006); box('panel', 12.78, LB, TOP - .045, TOP, -HW, HW, .006);
quad('inside', [.16, RAIL1 - .02, -HW + .07], [12.74, RAIL1 - .02, -HW + .07], [12.74, RAIL1 - .02, HW - .07], [.16, RAIL1 - .02, HW - .07], [0, 1, 0]);

/* evaporator: long insulated drum near the far side, its two water pipes come out on the pipe side */
const EY = CONN, EZ = -.628;
turn('rubber', [2.525, EY, EZ], [1, 0, 0], [[-.11, 0], [-.10, .12], [-.05, .26], [0, .30], [0, .343], [.1, .343], [.1, .305], [3.95, .305], [3.95, .343], [4.05, .343], [4.05, .30], [4.10, .26], [4.15, .12], [4.16, 0]], 36);
for (const x of [SX, RX]) { cyl('rubber', [x, CONN, EZ + .25], [x, CONN, HW - .02], .108, 24); torus('dark', [x, CONN, HW - .32], [0, 0, 1], .112, .012, 24, 6); }
for (const x of [3.3, 5.8]) box('dark', x - .06, x + .06, SILL - .02, EY - .28, EZ - .22, EZ + .22);
cyl('rubber', [6.6, EY + .02, EZ], [7.3, EY + .02, EZ], .1, 20); cyl('rubber', [1.0, 1.55, EZ], [1.75, 1.55, EZ], .075, 18); cyl('copper', [1.75, 1.55, EZ], [2.45, 1.55, EZ], .027, 10);
cyl('copper', [1.07, 1.55, EZ], [1.07, 1.93, EZ], .021, 10); cyl('copper', [.3, 1.93, EZ], [9.7, 1.93, EZ], .021, 10); cyl('rubber', [.3, 1.90, .62], [9.7, 1.90, .62], .055, 14); cyl('copper', [.3, 1.92, .80], [9.7, 1.92, .80], .024, 10);

/* compressors: two closed boxes with removable doors */
for (const [a, b, n] of [[7.23, 8.56, 2], [9.0, 12.62, 3]]) {
  box('panel', a, b, SILL, RAIL0 - .012, -HW + .09, HW - .075, .01);
  for (let i = 0; i < n; i++) {
    const w = (b - a) / n, x = a + w * i;
    box('panel', x + .012, x + w - .012, SILL + .02, RAIL0 - .035, HW - .08, HW - .058, .006);
    box('dark', x + w / 2 - .075, x + w / 2 + .075, 1.60, 1.625, HW - .058, HW - .028, .008);
  }
}

/* electrical panel */
const EX = 13.40;
box('panel', LB, EX - .03, BASE, BASE + 2.69, -1.10, 1.10, .012);
for (const s of [-1, 1]) box('panel', EX - .03, EX, BASE + .10, BASE + 2.64, s < 0 ? -1.085 : .006, s < 0 ? -.006 : 1.085, .012);
box('panel', LB - .04, LEN, BASE + 2.69, BASE + 2.735, -1.13, 1.13, .012);
box('dark', EX, EX + .03, 2.36, 2.56, -.03, .03, .008);                                       // handle
box('panel', EX, EX + .05, 2.30, 2.70, .30, .72, .01); quad('screen', [EX + .0505, 2.42, .61], [EX + .0505, 2.42, .41], [EX + .0505, 2.60, .41], [EX + .0505, 2.60, .61], [1, 0, 0], [[0, 0], [1, 0], [1, 1], [0, 1]]);
for (const y of [1.36, 1.64]) for (let k = 0; k < 7; k++) box('dark', 13.02, 13.24, y + k * .03, y + .013 + k * .03, 1.10, 1.108, 0);
for (const x of [13.0, 13.28]) for (const z of [-.75, .75]) torus('zinc', [x, BASE + 2.775, z], [1, 0, 0], .032, .009, 16, 6);
quad('tag', [EX + .003, 2.02, .90], [EX + .003, 2.02, .20], [EX + .003, 2.155, .20], [EX + .003, 2.155, .90], [1, 0, 0], [[0, 0], [1, 0], [1, 1], [0, 1]]);

/* -------------------------------------------------------------- water pipes
   Blue = cold water leaving, red = warm water coming back. */
for (const [x, l] of [[SX, .25], [RX, .25]]) inFrame([x, CONN, HW + .045], [0, 0, 1], [0, 1, 0], () => flexible(l));
const ZC = HW + .40;
collar('blue', [SX, CONN, ZC - .045], [0, 0, 1]); collar('red', [RX, CONN, ZC - .045], [0, 0, 1]);
for (const x of [SX, RX]) cyl('zinc', [x, CONN, HW + .30], [x, CONN, ZC], .087, 24);
let v = clad('blue', 'flowS', [[SX, CONN, ZC], [SX, CONN, SZ], [SX, HIGH, SZ], [1.66, HIGH, SZ]]);
collar('blue', [1.615, HIGH, SZ], [1, 0, 0]);
inFrame([1.41, HIGH, SZ], [1, 0, 0], [0, 1, 0], flowMeter);
collar('blue', [1.205, HIGH, SZ], [-1, 0, 0]); v = clad('blue', 'flowS', [[1.16, HIGH, SZ], [.80, HIGH, SZ]], v + .5); collar('blue', [.755, HIGH, SZ], [1, 0, 0]);
inFrame([.666, HIGH, SZ], [1, 0, 0], [0, 1, 0], () => butterfly(1));
collar('blue', [.577, HIGH, SZ], [-1, 0, 0]); clad('blue', 'flowS', [[.532, HIGH, SZ], [CUT, HIGH, SZ]], v + .27);
clad('blue', null, [[-.10, HIGH + .02, SZ], [-.10, HIGH + .37, SZ], [-.52, HIGH + .37, SZ - .42], [CUT, HIGH + .37, SZ - .42]], 0, .19);  // branch to the pumps

v = clad('red', 'flowR', [[CUT, HIGH, RZ], [4.10, HIGH, RZ]]);
collar('red', [4.145, HIGH, RZ], [-1, 0, 0]); inFrame([4.235, HIGH, RZ], [1, 0, 0], [0, 1, 0], () => butterfly(1)); collar('red', [4.325, HIGH, RZ], [1, 0, 0]);
clad('red', 'flowR', [[4.37, HIGH, RZ], [RX, HIGH, RZ], [RX, CONN, RZ], [RX, CONN, ZC]], v + .27);
cyl('red', [5.35, HIGH - .02, RZ], [5.08, HIGH - .29, RZ], .098, 24); cyl('zinc', [5.08, HIGH - .29, RZ], [5.06, HIGH - .31, RZ], .115, 24);   // strainer

for (const [m, y, z] of [['blue', HIGH, SZ], ['blue', HIGH + .37, SZ - .42], ['red', HIGH, RZ]]) {   // cut ends: cladding, insulation, steel, water
  turn('ins', [CUT, y, z], [1, 0, 0], [[-.001, .0842], [-.0011, PR - .003]], 28); turn(m, [CUT, y, z], [1, 0, 0], [[-.0015, PR - .003], [-.0016, PR]], 28);
  turn('zinc', [CUT, y, z], [1, 0, 0], [[-.001, .077], [-.0011, .0842]], 28); turn(m === 'blue' ? 'waterS' : 'waterR', [CUT, y, z], [1, 0, 0], [[.02, 0], [.0199, .077]], 28);
}

/* sensors, gauges, flow switch, drains */
dial([SX + .095, 2.55, SZ + .095], [1, 0, 1]); sensor([SX + PR, 2.32, SZ], [1, 0, 0]); sensor([SX + PR, 2.10, SZ], [1, 0, 0]); dial([SX + .095, 1.98, SZ + .095], [1, 0, 1]);
dial([RX + .095, 2.55, RZ + .095], [1, 0, 1]); sensor([RX + PR, 2.32, RZ], [1, 0, 0]); sensor([RX + PR, 2.10, RZ], [1, 0, 0]); dial([RX + .095, 1.98, RZ + .095], [1, 0, 1]);
cyl('zinc', [2.14, HIGH + PR, SZ], [2.14, HIGH + PR + .06, SZ], .014, 8); box('redbox', 2.08, 2.20, HIGH + PR + .05, HIGH + PR + .14, SZ - .045, SZ + .045, .008);
drain([SX, CONN - PR, SZ - .02]); drain([RX, CONN - PR, RZ - .02]);

/* pipe supports */
const RK = [HW + .80, HW + 1.95], RT = HIGH - PR - .10;
for (const x of [-1.189, 1.08, 2.418, 4.806]) {
  for (const z of RK) { box('steel', x - .035, x + .035, DECK, RT, z - .035, z + .035, .005); box('steel', x - .08, x + .08, DECK, DECK + .012, z - .08, z + .08, .002); }
  box('steel', x - .036, x + .036, RT - .07, RT, RK[0] - (x < 0 ? .30 : .09), RK[1] + .09, .005);
  if (x < SX) clamp(x, SZ); clamp(x, RZ);
  if (x < 0) { const z = SZ - .42; box('steel', x - .03, x + .03, RT - .005, HIGH + .37 - PR - .09, z - .03, z + .03, .004); clamp(x, z, HIGH + .37); }
}
for (const [x, z] of [[SX, HW + .62], [RX, HW + .80]]) {
  box('steel', x - .03, x + .03, DECK, CONN - PR - .06, z - .03, z + .03, .004); box('steel', x - .07, x + .07, DECK, DECK + .01, z - .07, z + .07, .002); box('steel', x - .09, x + .09, CONN - PR - .06, CONN - PR + .004, z - .035, z + .035, .004);
}

/* one fan, drawn at the origin; 20 copies are placed later */
turn('fanNeck', [0, 0, 0], [0, 1, 0], [[0, .585], [.012, .545], [.05, .515], [.18, .50]], 36, true);
turn('fanRing', [0, .165, 0], [0, 1, 0], [[0, .502], [0, .525], [.165, .525], [.185, .515], [.19, .50], [.182, .488], [.10, .478], [0, .474], [-.12, .474]], 40);
turn('fanWell', [0, .03, 0], [0, 1, 0], [[0, 0], [0, .49]].reverse(), 30);
turn('fanHub', [0, .06, 0], [0, 1, 0], [[0, .13], [.215, .13], [.235, .115], [.236, 0]], 24);
for (let bl = 0; bl < 5; bl++) {
  const P = (q, w) => { const r = .115 + .35 * q, t = bl / 5 * 2 * Math.PI + .62 * q * q + w * (1.02 - .22 * q); return [r * Math.cos(t), .21 - (.115 - .045 * q) * w - .012 * Math.sin(Math.PI * w), r * Math.sin(t)]; };
  const N = (q, w) => { const h = .01, n = unit(cross(add(P(q, w + h), P(q, w - h), -1), add(P(q + h, w), P(q - h, w), -1))); return n[1] < 0 ? mul(n, -1) : n; };
  for (let i = 0; i < 7; i++) for (let j = 0; j < 5; j++) { const c = [[i / 7, j / 5], [(i + 1) / 7, j / 5], [(i + 1) / 7, (j + 1) / 5], [i / 7, (j + 1) / 5]]; quad('blade', ...c.map(a => P(...a)), c.map(a => N(...a))); }
}

/* ============================================================ three.js scene */
const phone = Math.min(innerWidth, innerHeight) < 560;
const renderer = new THREE.WebGLRenderer({ canvas, antialias: true, alpha: true, powerPreference: 'high-performance' });
renderer.outputEncoding = THREE.sRGBEncoding; renderer.toneMapping = THREE.ACESFilmicToneMapping; renderer.toneMappingExposure = .86;
renderer.shadowMap.enabled = true; renderer.shadowMap.type = THREE.PCFSoftShadowMap; renderer.shadowMap.autoUpdate = false;
let ratio = Math.min(devicePixelRatio || 1, phone ? 2 : 1.75);
const scene = new THREE.Scene(), camera = new THREE.PerspectiveCamera(28, 1, .3, 120);
const C = h => new THREE.Color(h).convertSRGBToLinear();

/* sky used only for reflections and soft light */
{
  const env = new THREE.Scene(), g = new THREE.SphereGeometry(40, 32, 24), col = [], p = g.attributes.position, top = C('#5f86b0'), hor = C('#b9c9d6'), low = C('#3b4045');
  for (let i = 0; i < p.count; i++) { const h = p.getY(i) / 40, c = h > 0 ? hor.clone().lerp(top, Math.pow(h, .55)) : hor.clone().lerp(low, Math.min(1, -h * 5)); col.push(c.r, c.g, c.b); }
  g.setAttribute('color', new THREE.Float32BufferAttribute(col, 3));
  env.add(new THREE.Mesh(g, new THREE.MeshBasicMaterial({ vertexColors: true, side: THREE.BackSide })));
  const lamp = (x, y, z, w, h, k) => { const m = new THREE.Mesh(new THREE.PlaneGeometry(w, h), new THREE.MeshBasicMaterial({ side: THREE.DoubleSide })); m.material.color.setScalar(k); m.position.set(x, y, z); m.lookAt(0, 0, 0); env.add(m); };
  lamp(16, 20, 12, 12, 7, 9); lamp(-6, 24, 14, 26, 3.4, 5); lamp(-18, 12, -14, 10, 8, 2.4);
  const pm = new THREE.PMREMGenerator(renderer); scene.environment = pm.fromScene(env, .02).texture; pm.dispose();
}
const sun = new THREE.DirectionalLight(C('#fff0da'), 2.5);
sun.position.set(13.4, 17.5, 14.6); sun.target.position.set(6.6, 1, .6); sun.castShadow = true;
Object.assign(sun.shadow.camera, { left: -12, right: 12, top: 8.5, bottom: -8.5, near: 4, far: 42 });
sun.shadow.mapSize.set(phone ? 2048 : 3072, phone ? 2048 : 3072); sun.shadow.bias = -.0004; sun.shadow.normalBias = .018;
const rim = new THREE.DirectionalLight(C('#c4d9f2'), .62); rim.position.set(-9, 6, -12); scene.add(sun, sun.target, rim);

/* drawn textures */
const tex = (w, h, draw, o = {}) => { const c = document.createElement('canvas'); c.width = w; c.height = h; draw(c.getContext('2d'), w, h); const t = new THREE.CanvasTexture(c); t.wrapS = t.wrapT = THREE.RepeatWrapping; t.anisotropy = 8; t.encoding = THREE.sRGBEncoding; Object.assign(t, o); return t; };
let seed = 7; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
const roofT = tex(1024, 1024, (g, w, h) => {
  g.fillStyle = '#8f928f'; g.fillRect(0, 0, w, h);
  for (let i = 0; i < 2600; i++) { const r = 3 + rnd() * 26; g.fillStyle = `rgba(${rnd() < .5 ? '255,255,250' : '70,74,78'},${.008 + rnd() * .016})`; g.beginPath(); g.arc(rnd() * w, rnd() * h, r, 0, 7); g.fill(); }
  for (let i = 0; i < 9000; i++) { g.fillStyle = `rgba(${rnd() < .5 ? '255,255,255' : '50,52,55'},.10)`; g.fillRect(rnd() * w, rnd() * h, 1.6, 1.6); }
  g.strokeStyle = 'rgba(60,64,68,.42)'; g.lineWidth = 4; for (const k of [0, .5]) { g.beginPath(); g.moveTo(k * w + 2, 0); g.lineTo(k * w + 2, h); g.moveTo(0, k * h + 2); g.lineTo(w, k * h + 2); g.stroke(); }
}); roofT.repeat.set(1 / 2.4, 1 / 2.4);
const grateT = tex(1024, 768, (g, w, h) => {
  g.fillStyle = '#2b3136'; g.fillRect(0, 0, w, h); g.fillStyle = '#8d979f'; for (let i = 0; i < 36; i++) g.fillRect(0, i * h / 36 + 4, w, 8); g.fillStyle = '#7d878f'; for (let i = 0; i < 12; i++) g.fillRect(i * w / 12 + 30, 0, 9, h);
  g.strokeStyle = '#a5aeb5'; g.lineWidth = 16; g.strokeRect(0, 0, w, h);
}); grateT.repeat.set(1 / 1.2, 1 / .9);
const coilT = tex(256, 256, (g, w, h) => { g.fillStyle = '#23272b'; g.fillRect(0, 0, w, h); for (let i = 0; i < 64; i++) { g.fillStyle = i % 2 ? '#14171a' : '#30363b'; g.fillRect(i * 4, 0, 3, h); } g.fillStyle = '#4b535a'; for (let i = 0; i < 16; i++) g.fillRect(0, i * 16, w, 3); }); coilT.repeat.set(2.6, 2.6);
const plateT = tex(512, 512, (g, w, h) => {
  const X = s => (s + .635) / 1.27 * w, Y = t => t / (vT - vB) * h;
  g.fillStyle = '#fff'; g.fillRect(0, 0, w, h);
  for (const s of [-1, 1]) {
    const q = [[.45, .13], [.17, .13], [.17, .37], [.375, .43]];
    g.beginPath(); q.forEach(([a, b], i) => g[i ? 'lineTo' : 'moveTo'](X(a * s), Y(b))); g.closePath(); g.fillStyle = '#f1f1ee'; g.fill(); g.strokeStyle = '#8b8a80'; g.lineWidth = 3; g.stroke();
    g.fillStyle = '#77766e'; for (const [a, b] of [[.42, .15], [.19, .15], [.19, .355], [.365, .405], [.12, .55], [.10, .95]]) { g.beginPath(); g.arc(X(a * s), Y(b), 3, 0, 7); g.fill(); }
  }
  const s = g.createLinearGradient(0, 0, 0, h); s.addColorStop(0, 'rgba(0,0,0,.18)'); s.addColorStop(.08, 'rgba(0,0,0,0)'); g.fillStyle = s; g.fillRect(0, 0, w, h);
});
const guardT = tex(512, 512, (g, w) => {
  const c = w / 2; g.strokeStyle = '#14171a'; for (let r = .15; r < 1; r += .0607) { g.lineWidth = 3.2; g.beginPath(); g.arc(c, c, r * c, 0, 7); g.stroke(); }
  g.lineWidth = 5; for (let i = 0; i < 8; i++) { const a = i / 8 * 2 * Math.PI; g.beginPath(); g.moveTo(c + Math.cos(a) * c * .15, c + Math.sin(a) * c * .15); g.lineTo(c + Math.cos(a) * c, c + Math.sin(a) * c); g.stroke(); }
});
const arrowT = tex(128, 256, (g, w, h) => {
  g.lineCap = 'round'; g.lineJoin = 'round'; g.strokeStyle = '#fff'; g.lineWidth = 17; g.beginPath(); g.moveTo(w * .22, h * .56); g.lineTo(w * .5, h * .38); g.lineTo(w * .78, h * .56); g.stroke();
});
const tagT = tex(1400, 270, () => {}); const tagDraw = () => {
  const c = tagT.image, g = c.getContext('2d'), rows = '3x7cznj 20d4kzl 2vpmlwd 2vjxwf1 2vqxmxp 20islz5 3xbl6yn i6z9c 2xjetto 53lkkt 2795no6 1i27h7j 1vql1rv mbrj2f 1ne8j4y 2hav4y4 3hkl4tt 25tr9t9 2rmiqr8 1t90s8v 1c4gr7f 3umjpqh 2c5osv2 225vlvo 2rc7t9s actn9 3x4lpau 20fyi3i 2vj4vzt 2vjt1gb 2vozm24 20e61wc 3xh2aqy'.split(' ');
  g.fillStyle = '#fff'; g.fillRect(0, 0, 1400, 270); g.fillStyle = '#bfbfbf'; g.fillRect(0, 0, 90, 270); g.fillStyle = '#4a4a4a'; g.beginPath(); g.arc(45, 97, 17, 0, 7); g.fill();
  g.fillStyle = '#000'; g.textAlign = 'center'; g.font = '700 30px "IBM Plex Sans",Arial,sans-serif'; g.fillText('CH', 45, 235); g.font = '700 124px "IBM Plex Sans",Arial,sans-serif'; g.fillText('CH-WC-01', 610, 178);
  rows.forEach((r, y) => { let n = 0; for (const ch of r) n = n * 36 + parseInt(ch, 36); for (let x = 32; x >= 0; x--) { if (n % 2) g.fillRect(1146 + x * 6.6, 26 + y * 6.6, 6.8, 6.8); n = Math.floor(n / 2); } });
  tagT.needsUpdate = true;
}; tagDraw(); if (document.fonts) document.fonts.load('700 124px "IBM Plex Sans"', 'CH-WC-01').then(tagDraw).catch(() => {});

/* materials */
const S = (color, rough, metal, o = {}) => new THREE.MeshStandardMaterial({ color: C(color), roughness: rough, metalness: metal, ...o });
const PAINT = '#bbbab0';
const mats = {
  roof: S('#ffffff', .95, 0, { map: roofT }), conc: S('#a9aaa6', .95, 0), steel: S('#6f7d89', .48, .35), grate: S('#ffffff', .62, .35, { map: grateT }), rail: S('#b9c3ca', .34, .75),
  yellow: S('#f2b61b', .5, 0), panel: S(PAINT, .46, .05), plate: S(PAINT, .46, .05, { map: plateT, side: THREE.DoubleSide }), coil: S('#ffffff', .7, .3, { map: coilT, side: THREE.DoubleSide }), inside: S('#0c0e10', 1, 0),
  dark: S('#1d2124', .5, .1), rubber: S('#17191b', .82, 0), spring: S('#a52a1e', .5, .1), zinc: S('#c3c9cd', .32, .85), white: S('#e9ecee', .4, 0), copper: S('#b86a3c', .35, .85), redbox: S('#d8261c', .4, 0), ins: S('#2a2d30', .95, 0),
  blue: S('#0c46ad', .16, .12), red: S('#d3201f', .16, .10), waterS: S('#3ea2ff', .2, 0, { emissive: C('#1668c8') }), waterR: S('#ff8a75', .2, 0, { emissive: C('#a02a1c') }),
  tag: new THREE.MeshStandardMaterial({ map: tagT, roughness: .4 }), screen: S('#123a5c', .25, 0, { emissive: C('#1d6fae') }),
  fanNeck: S(PAINT, .46, .05), fanRing: S('#1a1d20', .5, .05), fanWell: S('#07090a', 1, 0), fanHub: S('#3a4147', .45, .3), blade: S('#6f7a83', .42, .25, { side: THREE.DoubleSide })
};
const flow = { flowS: arrowT.clone(), flowR: arrowT.clone() };
for (const k in flow) { flow[k].needsUpdate = true; mats[k] = new THREE.MeshBasicMaterial({ map: flow[k], transparent: true, opacity: .95, depthWrite: false, toneMapped: false }); }
const geo = b => { const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(b.p, 3)); g.setAttribute('normal', new THREE.Float32BufferAttribute(b.n, 3)); g.setAttribute('uv', new THREE.Float32BufferAttribute(b.u, 2)); return g; };
const many = new Set(['fanNeck', 'fanRing', 'fanWell', 'fanHub', 'blade']);
for (const k in bins) if (!many.has(k)) { const m = new THREE.Mesh(geo(bins[k]), mats[k]); m.castShadow = !/^(flow|roof|tag|screen|water)/.test(k); m.receiveShadow = !/^flow/.test(k); m.matrixAutoUpdate = false; if (/^flow/.test(k)) m.renderOrder = 2; scene.add(m); }

const fans = []; for (let i = 0; i < 10; i++) for (const z of fanZ) fans.push([fanX(i), z]);
const M = new THREE.Matrix4(), inst = {};
for (const k of many) { const m = inst[k] = new THREE.InstancedMesh(geo(bins[k]), mats[k], 20); m.castShadow = k === 'fanRing' || k === 'fanNeck'; m.receiveShadow = true; m.frustumCulled = false; fans.forEach(([x, z], i) => m.setMatrixAt(i, M.makeTranslation(x, TOP, z))); scene.add(m); }
{ const g = new THREE.CircleGeometry(.5, 40); g.rotateX(-Math.PI / 2); const m = new THREE.InstancedMesh(g, new THREE.MeshStandardMaterial({ map: guardT, transparent: true, depthWrite: false, roughness: .5, side: THREE.DoubleSide }), 20); m.frustumCulled = false; fans.forEach(([x, z], i) => m.setMatrixAt(i, M.makeTranslation(x, TOP + .346, z))); m.renderOrder = 1; scene.add(m); }
const spin = t => { fans.forEach(([x, z], i) => { M.makeRotationY(-(t * 7.4 + i * 1.7)); M.setPosition(x, TOP, z); inst.blade.setMatrixAt(i, M); }); inst.blade.instanceMatrix.needsUpdate = true; };

/* soft contact shadows, drawn once */
const shade = (x0, x1, z0, z1, y, blur, a) => {
  const W = x1 - x0 + 2 * blur, D = z1 - z0 + 2 * blur, k = 24, t = tex(Math.round(W * k), Math.round(D * k), (g, w, h) => { const im = g.createImageData(w, h), f = d => { const q = Math.min(1, Math.max(0, d / (2 * blur))); return q * q * (3 - 2 * q); }; for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) im.data[(j * w + i) * 4 + 3] = 255 * a * f(Math.min(i, w - i) / k) * f(Math.min(j, h - j) / k); g.putImageData(im, 0, 0); });
  const m = new THREE.Mesh(new THREE.PlaneGeometry(W, D), new THREE.MeshBasicMaterial({ map: t, transparent: true, depthWrite: false, toneMapped: false })); m.rotation.x = -Math.PI / 2; m.position.set((x0 + x1) / 2, y, (z0 + z1) / 2); scene.add(m);
};
shade(PX0, PX1, PZ0, PZ1, .004, .38, .55); shade(0, LEN, -HW, HW, DECK + .003, .22, .62); shade(-2.75, 16.95, -3.05, 4.75, -.26, 1.7, .55);

/* air. Warm air: a soft rising column over every fan. Outside air: streaks pulled into the openings between the coils. */
const noiseT = tex(256, 256, (g, w, h) => {                   // soft vertical streaks that tile both ways
  g.fillStyle = '#000'; g.fillRect(0, 0, w, h); g.globalCompositeOperation = 'lighter';
  for (let i = 0; i < 150; i++) { const x = rnd() * w, y = rnd() * h, a = 5 + rnd() * 13, b = 34 + rnd() * 74, k = .10 + rnd() * .22; for (const dx of [-w, 0, w]) for (const dy of [-h, 0, h]) { g.save(); g.translate(x + dx, y + dy); g.scale(a, b); const r = g.createRadialGradient(0, 0, 0, 0, 0, 1); r.addColorStop(0, `rgba(255,255,255,${k})`); r.addColorStop(1, 'rgba(255,255,255,0)'); g.fillStyle = r; g.fillRect(-1, -1, 2, 2); g.restore(); } }
}, { encoding: THREE.LinearEncoding });
const air = { t: { value: 0 }, n: { value: noiseT } };
{
  const R = 2.15, g = new THREE.CylinderGeometry(1, 1, 1, 36, 18, true); g.translate(0, .5, 0);
  const m = new THREE.ShaderMaterial({
    transparent: true, depthWrite: false, side: THREE.DoubleSide, uniforms: air,
    vertexShader: `uniform float t; varying vec2 w; varying float h,e;
      void main(){ vec4 o=instanceMatrix*vec4(0.,0.,0.,1.); float id=o.x*1.7+o.z*3.1; h=position.y; float r=mix(.43,.70,pow(h,.8));
        vec3 p=vec3(position.x*r,h*${R.toFixed(2)},position.z*r); p.x+=(-.34*h+.07*sin(h*5.-t*1.6+id))*h; p.z+=.06*sin(h*4.-t*1.3+id*2.)*h;
        vec4 v=viewMatrix*(o+vec4(p,0.)); vec3 n=normalize(mat3(viewMatrix)*vec3(position.x,.12,position.z)); e=abs(dot(n,normalize(-v.xyz)));
        w=vec2(uv.x*2.+id*.13,h*.62-t*.30+id*.21); gl_Position=projectionMatrix*v; }`,
    fragmentShader: `uniform sampler2D n; varying vec2 w; varying float h,e;
      void main(){ float k=texture2D(n,w).r*.75+texture2D(n,w*vec2(1.7,1.9)+.37).r*.45; float up=max(0.,1.-h), a=smoothstep(.02,.26,h)*up*sqrt(up)*pow(max(e,0.),1.7)*(.13+k*.42);
        gl_FragColor=vec4(mix(vec3(1.,.74,.54),vec3(1.,.93,.86),smoothstep(.05,.7,h)),min(a,.36)); }`
  });
  const q = new THREE.InstancedMesh(g, m, 20); q.frustumCulled = false; q.renderOrder = 5; fans.forEach(([x, z], i) => q.setMatrixAt(i, M.makeTranslation(x, TOP + .30, z))); scene.add(q);
}
{
  const A = [], B = [], P = [];
  for (let i = 0; i < 9; i++) for (const s of [-1, 1]) for (let j = 0; j < 3; j++) { const x = (fanX(i) + fanX(i + 1)) / 2, y = 2.40 + j * .36; A.push(x, y - .16 + .05 * j, s * (HW + 1.55)); B.push(x, y, s * (HW - .30)); P.push(i * .173 + j * .41 + (s > 0 ? 0 : .5), .15 - .025 * j, .085 - .02 * j); }
  const n = 14, pos = [], idx = []; for (let i = 0; i <= n; i++) pos.push(i / n, -1, 0, i / n, 1, 0); for (let i = 0; i < n; i++) idx.push(i * 2, i * 2 + 1, i * 2 + 2, i * 2 + 1, i * 2 + 3, i * 2 + 2);
  const g = new THREE.InstancedBufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setIndex(idx); const at = (k, a) => g.setAttribute(k, new THREE.InstancedBufferAttribute(new Float32Array(a), 3)); at('a', A); at('b', B); at('q', P); g.instanceCount = A.length / 3;
  const m = new THREE.ShaderMaterial({
    transparent: true, depthWrite: false, side: THREE.DoubleSide, uniforms: air,
    vertexShader: `attribute vec3 a,b,q; uniform float t; varying float s,u; varying vec2 w;
      void main(){ u=position.x; s=position.y; vec4 p=modelViewMatrix*vec4(mix(a,b,u),1.), p1=modelViewMatrix*vec4(b,1.), p0=modelViewMatrix*vec4(a,1.);
        vec2 d=normalize(p1.xy/-p1.z-p0.xy/-p0.z); p.xy+=vec2(-d.y,d.x)*s*mix(q.y,q.z,smoothstep(0.,.8,u)); w=vec2(s*.11+q.x,u*.9-t*.42+q.x); gl_Position=projectionMatrix*p; }`,
    fragmentShader: `uniform sampler2D n; varying float s,u; varying vec2 w; void main(){ float k=texture2D(n,w).r; float e=1.-s*s; gl_FragColor=vec4(.70,.88,1.,e*e*smoothstep(0.,.42,u)*(1.-smoothstep(.84,1.,u))*(.10+k*.85)*.85); }`
  });
  const q = new THREE.Mesh(g, m); q.frustumCulled = false; q.renderOrder = 5; scene.add(q);
}

/* ================================================================== camera */
const D2R = Math.PI / 180, cam = { az: 0, el: 0, d: 20, t: new THREE.Vector3() }, home = { az: 0, el: 0, d: 20, t: new THREE.Vector3() };
const frame = [[0, TOP + .37, -HW], [0, TOP + .37, HW], [LEN, 3.75, HW], [LEN, 3.75, -HW], [PX0, DECK, PZ0], [PX0, .4, PZ1], [PX1, DECK, PZ0], [PX1, .4, PZ1], [PX1 + 1.35, 0, SZ1], [PX1 + 1.35, 0, SZ0], [CUT, HIGH + .5, SZ], [CUT, HIGH, RZ], [.7, 5.0, 0], [12, 4.9, 0]].map(p => new THREE.Vector3(...p));
/* labels: pins with a stem of fixed height on screen */
const pins = [
  { at: [4.95, HIGH + PR, RZ], h: 128, c: '#ff7a6b', t: 'Warm water back', b: '28 °C' },
  { at: [-1.75, HIGH + PR, SZ], h: 52, c: '#5aa9ff', t: 'Cold water to the halls', b: '19 °C' },
  { at: [11.6, TOP + 1.25, -.2], h: 44, c: '#ff8a4d', t: 'Warm air out', mid: 1 },
  { at: [9.96, 2.95, HW + .25], h: 28, c: '#9fdcff', t: 'Outside air in', side: 1, mid: 1 }
].map(p => { const n = document.createElement('div'); n.className = 'nh-lb'; n.style.cssText = `--h:${p.h}px;--c:${p.c}`; n.innerHTML = `<i></i><span>${p.t}${p.b ? `<b>${p.b}</b>` : ''}</span>`; root.querySelector('.nh-labels').append(n); return { ...p, n, v: new THREE.Vector3(...p.at) }; });
let W = 0, H = 0, lid = 0;                                     // lid: labels stay below this line while the title is showing
const dirOf = (az, el) => new THREE.Vector3(Math.cos(az) * Math.cos(el), Math.sin(el), Math.sin(az) * Math.cos(el));
function layout() {
  W = canvas.clientWidth; H = canvas.clientHeight; if (!W || !H) return;
  renderer.setPixelRatio(ratio); renderer.setSize(W, H, false);
  const a = W / H, tall = a < .8, mid = !tall && a < 1.25; camera.aspect = a; camera.fov = tall ? 34 : 25; camera.updateProjectionMatrix();
  home.az = (tall ? 27 : mid ? 42 : 47) * D2R; home.el = (tall ? 36 : mid ? 28 : 25) * D2R;
  const at = root.getBoundingClientRect().top, rel = q => { const r = root.querySelector(q).getBoundingClientRect(); return { top: r.top - at, bottom: r.bottom - at }; }, head = rel('.nh-head'), foot = rel('.nh-foot'), over = head.top < H / 3; lid = over ? head.bottom - 2 : -2;
  const x0 = tall ? -.97 : -.94, x1 = -x0; let y1 = over ? 1 - 2 * (head.bottom + 14) / H : .95, y0 = over ? -1 + 2 * (H - foot.top + 12) / H : -.92;
  if (y1 - y0 < 1.05) { y1 = Math.min(.95, Math.max(y1, y0 + 1.05)); y0 = y1 - 1.05; }   // very short windows: let the picture run under the words
  for (const p of pins) { p.stem = Math.round(p.h * (over ? .8 : 1) * Math.min(1, H / 700)); p.now = 0; p.w = p.n.lastChild.offsetWidth; }
  const spots = frame.map(v => [v, 0, 0]).concat(pins.map(p => [p.v, 0, Math.min(.3 * (y1 - y0), 2 * (p.stem + 36) / H), tall ? 0 : 2 * (p.mid ? p.w / 2 : p.w) / W]));
  const d = dirOf(home.az, home.el), r = new THREE.Vector3(d.z, 0, -d.x).normalize(), u = new THREE.Vector3().crossVectors(d, r), tv = Math.tan(camera.fov * D2R / 2), th = tv * a, T = new THREE.Vector3(7, 2, .8); let D = 26;
  for (let k = 0; k < 16; k++) {                                // size and centre the model inside the free area
    let a0 = 9, a1 = -9, b0 = 9, b1 = -9; for (const [p, ex, ey, ew = 0] of spots) { const q = p.clone().sub(T), z = D - q.dot(d), X = q.dot(r) / z / th, Y = q.dot(u) / z / tv; a0 = Math.min(a0, X - ex); a1 = Math.max(a1, X + ew); b0 = Math.min(b0, Y); b1 = Math.max(b1, Y + ey); }
    D *= Math.pow(Math.max((a1 - a0) / (x1 - x0), (b1 - b0) / (y1 - y0)), .8);
    T.addScaledVector(r, ((a0 + a1) / 2 - (x0 + x1) / 2) * D * th * .8).addScaledVector(u, ((b0 + b1) / 2 - (y0 + y1) / 2) * D * tv * .8);
  }
  home.d = D; home.t.copy(T); if (!touched) Object.assign(cam, { az: home.az, el: home.el, d: D }), cam.t.copy(T);
}
let glide = 0, from = null, touched = false, playing = !matchMedia('(prefers-reduced-motion: reduce)').matches, clock = 0, intro = playing ? 0 : 1, sway = 0;
const ease = x => x * x * x * (x * (6 * x - 15) + 10);
function place() {
  let { az, el, d } = cam, t = cam.t;
  if (!touched) {
    az = home.az + Math.sin(sway * .16) * 11 * D2R; el = home.el + Math.sin(sway * .11) * 2.2 * D2R; d = home.d; t = home.t;
    if (intro < 1) { const k = ease(intro), a = 13 * D2R, b = 5.5 * D2R, near = new THREE.Vector3(12.6, 2.25, 1.35); az = a + (az - a) * k; el = b + (el - b) * k; d = Math.exp(Math.log(W < H ? 13.5 : 10.5) * (1 - k) + Math.log(d) * k); t = near.lerp(home.t, k); }
    if (glide > 0) { const k = 1 - ease(glide), turnBy = Math.atan2(Math.sin(az - from.az), Math.cos(az - from.az)); az = from.az + turnBy * k; el = from.el + (el - from.el) * k; d = Math.exp(Math.log(from.d) * (1 - k) + Math.log(d) * k); t = from.t.clone().lerp(home.t, k); }
    Object.assign(cam, { az, el, d }); cam.t.copy(t);
  }
  root.classList.toggle('near', touched && cam.d < home.d * .8);
  camera.position.copy(t).addScaledVector(dirOf(az, el), d); camera.lookAt(t); camera.updateMatrixWorld();
}

function label() {
  const v = new THREE.Vector3(), side = Math.sin(cam.az), done = [];
  for (const p of pins) {
    v.copy(p.v).project(camera); const x = (v.x + 1) / 2 * W, y = (1 - v.y) / 2 * H, ok = v.z < 1 && x > 0 && x < W && y > 0 && y < H + 40 && (touched || intro > .82) && !(p.side && side < .12), top = root.classList.contains('near') ? -2 : lid;
    const left = Math.min(W - 8 - p.w, Math.max(8, p.mid ? x - p.w / 2 : x - 14)); let h = p.stem;
    if (ok) { for (const q of done) if (left < q.r + 6 && left + p.w > q.l - 6 && y - h > q.t - 6 && y - h - 32 < q.b + 6) h = y - q.t + 6; if (y - h - 32 >= top) done.push({ l: left, r: left + p.w, t: y - h - 32, b: y - h }); }
    const show = ok && y - h - 32 >= top;
    p.now = p.now ? p.now + (h - p.now) * .2 : h;
    p.n.style.transform = `translate(${x.toFixed(1)}px,${y.toFixed(1)}px)`; p.n.style.setProperty('--h', p.now.toFixed(1) + 'px'); p.n.lastChild.style.transform = `translateX(${(left - x).toFixed(1)}px)`; p.n.style.opacity = show ? 1 : 0;
  }
}

/* touch, mouse, wheel, keys */
const keepIn = () => { cam.el = Math.min(86 * D2R, Math.max(2 * D2R, cam.el)); cam.d = Math.min(home.d * 1.5, Math.max(2.2, cam.d)); cam.t.set(Math.min(16, Math.max(-2.5, cam.t.x)), Math.min(4.5, Math.max(.2, cam.t.y)), Math.min(4.5, Math.max(-2.5, cam.t.z))); };
const backBtn = root.querySelector('.nh-back');
const grab = () => { touched = true; backBtn.hidden = false; draw(); };
backBtn.addEventListener('click', () => { touched = false; intro = 1; sway = 0; glide = 1; from = { az: cam.az, el: cam.el, d: cam.d, t: cam.t.clone() }; backBtn.hidden = true; canvas.focus({ preventScroll: true }); if (!playing) glide = 0; draw(); });
const pts = new Map(); let two = null;
canvas.addEventListener('pointerdown', ev => { canvas.setPointerCapture(ev.pointerId); pts.set(ev.pointerId, [ev.clientX, ev.clientY]); two = null; });
canvas.addEventListener('pointermove', ev => {
  const p = pts.get(ev.pointerId); if (!p) return; const dx = ev.clientX - p[0], dy = ev.clientY - p[1]; p[0] = ev.clientX; p[1] = ev.clientY;
  const pan = (x, y) => { const k = 2 * cam.d * Math.tan(camera.fov * D2R / 2) / H, r = new THREE.Vector3().setFromMatrixColumn(camera.matrix, 0), u = new THREE.Vector3().setFromMatrixColumn(camera.matrix, 1); cam.t.addScaledVector(r, -x * k).addScaledVector(u, y * k); };
  if (pts.size === 1) { if (ev.shiftKey || ev.buttons === 2) pan(dx, dy); else { cam.az += dx * .0052; cam.el += dy * .0044; } }
  else { const [a, b] = [...pts.values()], s = Math.hypot(a[0] - b[0], a[1] - b[1]), c = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2]; if (two) { cam.d *= two.s / s; pan(c[0] - two.c[0], c[1] - two.c[1]); } two = { s, c }; }
  keepIn(); grab();
});
for (const t of ['pointerup', 'pointercancel']) canvas.addEventListener(t, ev => { pts.delete(ev.pointerId); two = null; });
canvas.addEventListener('contextmenu', ev => ev.preventDefault());
canvas.addEventListener('wheel', ev => { ev.preventDefault(); cam.d *= Math.exp(Math.sign(ev.deltaY) * Math.min(.18, Math.abs(ev.deltaY) * .0014)); keepIn(); grab(); }, { passive: false });
canvas.addEventListener('keydown', ev => { const k = { ArrowLeft: [.09, 0, 1], ArrowRight: [-.09, 0, 1], ArrowUp: [0, .06, 1], ArrowDown: [0, -.06, 1], '+': [0, 0, .88], '=': [0, 0, .88], '-': [0, 0, 1.14] }[ev.key]; if (!k) return; ev.preventDefault(); cam.az += k[0]; cam.el += k[1]; cam.d *= k[2]; keepIn(); grab(); });

/* draw loop */
const btn = root.querySelector('.nh-play'), setBtn = () => { btn.textContent = playing ? 'Pause' : 'Play'; };
let last = 0, slow = 0, seen = 0, queued = 0, ended = false;
function paint() { spin(clock); flow.flowS.offset.y = -(clock * .95 % 1); flow.flowR.offset.y = -(clock * .95 % 1); air.t.value = clock; place(); renderer.render(scene, camera); label(); }
function tick(now) {
  queued = 0; if (ended) return; const dt = last ? Math.min(.1, (now - last) / 1000) : 0; last = now;
  if (playing) {
    clock += dt; if (glide > 0) glide = Math.max(0, glide - dt / 1.1); else if (intro < 1) intro = Math.min(1, intro + dt / 5.2); else if (!touched) sway += dt;
    if (++seen > 20 && dt) { slow = slow * .92 + dt * .08; if (seen > 60 && slow > .036 && ratio > 1) { ratio = Math.max(1, ratio * .8); seen = 0; slow = 0; renderer.setPixelRatio(ratio); renderer.setSize(W, H, false); } }
  }
  paint(); if (playing) queued = requestAnimationFrame(tick);
}
const draw = () => { if (!queued && !ended) queued = requestAnimationFrame(tick); };
btn.addEventListener('click', () => { playing = !playing; last = 0; setBtn(); draw(); });
const again = () => { if (!ended) { layout(); draw(); } }; addEventListener('resize', again);
setBtn(); layout(); renderer.shadowMap.needsUpdate = true; root.querySelector('.nh-msg').remove(); draw();
if (document.fonts) document.fonts.ready.then(again);

return () => {                                                // called when the visitor leaves the page
  ended = true; cancelAnimationFrame(queued); removeEventListener('resize', again);
  scene.traverse(o => { if (o.geometry) o.geometry.dispose(); }); for (const k in mats) { if (mats[k].map) mats[k].map.dispose(); mats[k].dispose(); }
  renderer.dispose(); renderer.forceContextLoss();
};
};
})();

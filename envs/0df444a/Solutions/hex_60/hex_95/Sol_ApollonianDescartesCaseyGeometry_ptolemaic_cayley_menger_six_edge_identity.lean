-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.ptolemaic_cayley_menger_six_edge_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:02:05.716685+00:00
-- url     : https://prove2.me/submissions/fa5309e4-76b6-4cf6-bc41-7603e3b8fe3c

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry
theorem solution (x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    let d12 := (x1 - x2) ^ 2 + (y1 - y2) ^ 2;
    let d13 := (x1 - x3) ^ 2 + (y1 - y3) ^ 2;
    let d14 := (x1 - x4) ^ 2 + (y1 - y4) ^ 2;
    let d23 := (x2 - x3) ^ 2 + (y2 - y3) ^ 2;
    let d24 := (x2 - x4) ^ 2 + (y2 - y4) ^ 2;
    let d34 := (x3 - x4) ^ 2 + (y3 - y4) ^ 2;
    detCM4 d12 d13 d14 d23 d24 d34 = 0 := by
  intro d12 d13 d14 d23 d24 d34
  simp only [d12, d13, d14, d23, d24, d34, detCM4, det4, det3]
  grind

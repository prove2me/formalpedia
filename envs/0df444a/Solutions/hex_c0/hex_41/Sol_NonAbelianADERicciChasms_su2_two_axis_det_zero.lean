-- Prove2me | solution 1 for NonAbelianADERicciChasms.su2_two_axis_det_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:46:56.868562+00:00
-- url     : https://prove2.me/submissions/6ff12609-d5c6-487d-828c-d9c38046ce80

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution (c1 c2 u1 u2 u3 v1 v2 v3 : Int) :
    let m11 := c1 * u1 * u1 + c2 * v1 * v1
    let m12 := c1 * u1 * u2 + c2 * v1 * v2
    let m13 := c1 * u1 * u3 + c2 * v1 * v3
    let m22 := c1 * u2 * u2 + c2 * v2 * v2
    let m23 := c1 * u2 * u3 + c2 * v2 * v3
    let m33 := c1 * u3 * u3 + c2 * v3 * v3
    m11 * (m22 * m33 - m23 * m23)
      - m12 * (m12 * m33 - m23 * m13)
      + m13 * (m12 * m23 - m22 * m13) = 0 := by
  dsimp only
  grind

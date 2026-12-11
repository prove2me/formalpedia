-- Prove2me | solution 1 for HadamardRenyiCore.rational_weight_denom_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:48:03.95348+00:00
-- url     : https://prove2.me/submissions/37fa0de2-8cb7-4986-906a-5213653f8fbb

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (a q t D : Int) (_hq : 0 < q) (hD : 0 < D)
    (ha : a * a < 8 * (q * q)) :
    0 < 8 * ((q * q) * (D * D)) - 8 * ((a * D) * (q * t)) + 16 * ((q * q) * (t * t)) := by
  nlinarith [sq_nonneg (4*(q*t) - a*D), mul_pos (mul_pos hD hD) (sub_pos.2 ha)]

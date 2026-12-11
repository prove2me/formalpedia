-- Prove2me | solution 1 for Width3Beyond3Tenths.thm30_r2b_z_lt_7d10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:26:56.003417+00:00
-- url     : https://prove2.me/submissions/37f643ff-2284-4013-a703-f7a5774441ce

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Mathlib.Tactic

open Width3Beyond3Tenths
theorem solution
    (S d z : Int) (_hS : 0 < S) (hd0 : 0 < d) (hd : 10000 * d ≤ 3045 * S) (hzd : z ≤ d)
    (hzineq : z * (2 * S - d - z) ≤ d * S) :
    10 * z < 7 * d := by
  by_contra h
  push_neg at h
  have hz : 0 < z := by linarith
  nlinarith [mul_nonneg (by linarith : (0:Int) ≤ 10 * z - 7 * d) (by linarith : (0:Int) ≤ 3045 * S - 10000 * d), mul_pos hz hd0, mul_pos hz _hS, mul_nonneg (by linarith : (0:Int) ≤ d - z) hz.le]

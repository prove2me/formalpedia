-- Prove2me | solution 1 for TapeMulV2.int_pow_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:01:31.015683+00:00
-- url     : https://prove2.me/submissions/82a0c22c-b92e-48d1-adf6-fbf5c81a8538

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (x : Int) : x ^ 2 = x * x := by
  show x ^ (1 + 1) = x * x
  rw [Int.pow_succ, Int.pow_one]

-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:26:12.954987+00:00
-- url     : https://prove2.me/submissions/551ac55f-556b-4948-933d-a00623b6af3e

import Mathlib

theorem solution (x : Int) : 0 ≤ x * x := by
  exact mul_self_nonneg x

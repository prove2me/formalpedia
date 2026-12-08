-- Prove2me | solution 3 for AvramDividend.Classical.bv_real_toNNReal_measurable_explicit_ws01c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:30.056507+00:00
-- url     : https://prove2.me/submissions/a2a1d6a8-90ac-4a2e-86b5-3660301f4623

import Mathlib

open MeasureTheory
open scoped NNReal
theorem solution :
    Measurable (Real.toNNReal : ℝ → ℝ≥0) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop

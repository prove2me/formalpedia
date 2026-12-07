-- Prove2me | solution 2 for AvramDividend.Classical.bv_real_toNNReal_measurable_explicit_ws01c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:02.98407+00:00
-- url     : https://prove2.me/submissions/aa145898-7366-42bc-9fcf-6a00519f2f04

import Mathlib

open MeasureTheory
open scoped NNReal
theorem solution :
    Measurable (Real.toNNReal : ℝ → ℝ≥0) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const

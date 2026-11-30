-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_rpow_zpow_product_eq
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:36:00.346236+00:00
-- url     : https://prove2.me/submissions/1d334c6f-c56a-478c-9d8b-b5c034c99bd7

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(k : ℤ) :
    Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) * (2 : ℝ) ^ (2 * k) =
      Real.rpow 2 ((k : ℝ) / 2) := by
  show (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) * (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ ((k : ℝ) / 2)
  rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
  congr 1; push_cast; ring

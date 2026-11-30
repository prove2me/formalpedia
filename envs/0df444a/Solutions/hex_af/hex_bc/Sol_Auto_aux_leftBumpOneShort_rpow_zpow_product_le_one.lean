-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_rpow_zpow_product_le_one
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:36:03.785414+00:00
-- url     : https://prove2.me/submissions/9bb6be47-38b0-4746-9e06-f2e0454efbb0

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(k : ℤ) (hk : k ≤ -1) :
    Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2) * (2 : ℝ) ^ (2 * k) ≤ 1 := by
  show (2 : ℝ) ^ (-(3 : ℝ) * (k : ℝ) / 2) * (2 : ℝ) ^ (2 * k) ≤ 1
  rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  have : (k : ℝ) ≤ -1 := by exact_mod_cast hk
  push_cast; linarith

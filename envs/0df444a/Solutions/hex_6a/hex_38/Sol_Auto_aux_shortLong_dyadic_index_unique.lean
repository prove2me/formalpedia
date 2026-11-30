-- Prove2me | solution 1 for Auto.aux_shortLong_dyadic_index_unique
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:53.073211+00:00
-- url     : https://prove2.me/submissions/de675ffc-e022-4b33-8947-04fee332bf03

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{x : ℝ} {k l : ℤ}
    (hk : (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1))
    (hl : (2 : ℝ) ^ l ≤ x ∧ x < (2 : ℝ) ^ (l + 1)) :
    k = l := by
  have h1 : k < l + 1 := by
    have : (2 : ℝ) ^ k < (2 : ℝ) ^ (l + 1) := lt_of_le_of_lt hk.1 hl.2
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
  have h2 : l < k + 1 := by
    have : (2 : ℝ) ^ l < (2 : ℝ) ^ (k + 1) := lt_of_le_of_lt hl.1 hk.2
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
  omega

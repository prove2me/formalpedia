-- Prove2me | solution 1 for Auto.aux_ennreal_sq_sum_le_card_mul_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:47:37.394622+00:00
-- url     : https://prove2.me/submissions/4637c4eb-211f-4fce-8405-e0a6be876376

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{ι : Type*} [Fintype ι]
    (a : ι → ℝ≥0∞) (ha : ∀ i, a i ≠ ∞) :
    (∑ i, a i) ^ 2 ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i, a i ^ 2 := by
  lift a to ι → ℝ≥0 using ha
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  simp only [Finset.card_univ] at h
  show (∑ i, (a i : ℝ≥0∞)) ^ 2 ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i, (a i : ℝ≥0∞) ^ 2
  exact_mod_cast h

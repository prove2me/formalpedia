-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_inverse_square_sum_le_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:42:43.1164+00:00
-- url     : https://prove2.me/submissions/c3490d43-2fb0-4663-8725-bdada83649e3

import Mathlib

theorem solution : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) ∧
    ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  have := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

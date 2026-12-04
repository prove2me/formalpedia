-- Prove2me | solution 2 for LefebvreLemmas.comb_four_mul_sum_sq_mul_choose
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:38:53.524651+00:00
-- url     : https://prove2.me/submissions/836b3c4b-25ba-4e11-9adb-dab741fb7e43

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) :
    4 * ∑ k ∈ Finset.range (n + 1), k ^ 2 * n.choose k = n * (n + 1) * 2 ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (k + 1) ^ 2 * (m + 1).choose (k + 1) = (m + 1) * (k * m.choose k) + (m + 1) * m.choose k := by
      intro k _
      have h := Nat.add_one_mul_choose_eq m k
      calc (k + 1) ^ 2 * (m + 1).choose (k + 1)
          = (k + 1) * ((m + 1).choose (k + 1) * (k + 1)) := by ring
        _ = (k + 1) * ((m + 1) * m.choose k) := by rw [h]
        _ = _ := by ring
    rw [Finset.sum_range_succ', Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Nat.sum_range_mul_choose, Nat.sum_range_choose]
    cases m with
    | zero => simp
    | succ p =>
      simp only [Nat.add_sub_cancel, zero_pow two_ne_zero, zero_mul, add_zero]
      ring

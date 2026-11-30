-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.label_range_collision
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:15:47.993947+00:00
-- url     : https://prove2.me/submissions/74e2d9b5-1c93-41f1-9257-93932d2941b3

import Mathlib
set_option autoImplicit false
theorem solution (p : ℕ) (hp : 0 < p) (m : ℕ → ℕ) (hm : ∀ r ∈ Finset.Ico p (2 * p), m r ≤ 2) :
    (∑ r ∈ Finset.Ico p (2 * p), ((m r : ℝ) / (2 * p)) ^ 2) ≤ (1 : ℝ) / p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  calc (∑ r ∈ Finset.Ico p (2 * p), ((m r : ℝ) / (2 * p)) ^ 2)
      ≤ ∑ _r ∈ Finset.Ico p (2 * p), ((2 : ℝ) / (2 * p)) ^ 2 := by
        apply Finset.sum_le_sum
        intro r hr
        have h2 : (m r : ℝ) ≤ 2 := by exact_mod_cast hm r hr
        have h0 : (0 : ℝ) ≤ m r := Nat.cast_nonneg _
        exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h2 (by positivity)) 2
    _ = (1 : ℝ) / p := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have : (2 * p - p : ℕ) = p := by omega
        rw [this]
        field_simp

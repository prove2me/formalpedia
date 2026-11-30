-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_entropy_tangent_taylor_claim
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:37:21.831787+00:00
-- url     : https://prove2.me/submissions/ad6f4b04-968b-4101-83e2-b87424a400d4

import Mathlib

theorem solution : ¬ (∀ γ q δ : ℝ, 0 < γ → γ < 9 / 35 → 0 < q → q < 1 →
    δ = γ * q * (1 - q) / (2 / 5 * (1 - 2 / 5)) →
    -(q - 2 / 5 * δ) * Real.log (q - 2 / 5 * δ) -
        (1 - (q - 2 / 5 * δ)) * Real.log (1 - (q - 2 / 5 * δ)) +
        2 / 5 * δ * (Real.log (1 - (q - 2 / 5 * δ)) - Real.log (q - 2 / 5 * δ)) <
      (-q * Real.log q - (1 - q) * Real.log (1 - q)) +
        γ ^ 2 * q * (1 - q) / (2 * (1 - 2 / 5) ^ 2) +
        1 / 3 * q * (γ * (1 - q) / (1 - 2 / 5)) ^ 3) := by
  intro h
  have h1 := h (1 / 4) (1 / 4) (25 / 128) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h1
  have l1 : Real.log (11 / 64) = Real.log (1 / 4) + Real.log (11 / 16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have l2 : Real.log (53 / 64) = Real.log (3 / 4) + Real.log (53 / 48) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [l1, l2] at h1
  -- bounds on the two logarithms
  have hA : Real.log (11 / 16) ≤ -(37 / 100 + 3 / 1000) := by
    have hx : |(5 / 16 : ℝ)| < 1 := by norm_num [abs_of_pos]
    have := Real.abs_log_sub_add_sum_range_le hx 8
    rw [show (1 : ℝ) - 5 / 16 = 11 / 16 by norm_num] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    rw [abs_le] at this
    norm_num [abs_of_pos] at this
    linarith [this.1, this.2]
  have hB : Real.log (53 / 48) ≤ 9912 / 100000 := by
    have hx : |(-5 / 48 : ℝ)| < 1 := by norm_num [abs_of_neg]
    have := Real.abs_log_sub_add_sum_range_le hx 4
    rw [show (1 : ℝ) - -5 / 48 = 53 / 48 by norm_num] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    rw [abs_le] at this
    norm_num [abs_of_neg] at this
    linarith [this.1, this.2]
  linarith [hA, hB]

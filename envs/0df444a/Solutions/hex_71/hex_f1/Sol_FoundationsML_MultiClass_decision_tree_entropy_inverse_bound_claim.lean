-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_entropy_inverse_bound_claim
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:23:15.543056+00:00
-- url     : https://prove2.me/submissions/90fa36c8-e82c-456c-9624-52bf10fdc160

import Mathlib

theorem solution : ¬ (∀ x : ℝ, 0 < x → x ≤ 1 / 2 →
    (-x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)) /
      (2 * Real.logb 2 (2 / (-x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)))) ≤ x) := by
  intro h
  have h4 := h (1 / 4) (by norm_num) (by norm_num)
  -- H(1/4) = 2 - (3/4) log₂ 3
  have hl2 : Real.log 2 > 0 := Real.log_pos (by norm_num)
  have hlb3 : Real.logb 2 3 < 1.6 := by
    rw [Real.logb, div_lt_iff₀ hl2]
    have : 5 * Real.log 3 < 8 * Real.log 2 := by
      have := Real.log_lt_log (by norm_num) (show (3:ℝ) ^ 5 < 2 ^ 8 by norm_num)
      rw [Real.log_pow, Real.log_pow] at this; push_cast at this; linarith
    linarith
  have hlb3' : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hH : -(1 / 4 : ℝ) * Real.logb 2 (1 / 4) - (1 - 1 / 4) * Real.logb 2 (1 - 1 / 4) =
      2 - 3 / 4 * Real.logb 2 3 := by
    have e1 : Real.logb 2 (1 / 4) = -2 := by
      rw [Real.logb, show (1 / 4 : ℝ) = ((2:ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      field_simp; push_cast; ring
    have e2 : Real.logb 2 (1 - 1 / 4) = Real.logb 2 3 - 2 := by
      rw [Real.logb, Real.logb, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num,
        Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      field_simp; push_cast; ring
    rw [e1, e2]; ring
  rw [hH] at h4
  set H : ℝ := 2 - 3 / 4 * Real.logb 2 3 with hHdef
  have hH08 : 0.8 < H := by rw [hHdef]; linarith
  have hH2 : H < 2 := by rw [hHdef]; linarith
  -- log₂(2/H) < 4/3
  have hL : Real.logb 2 (2 / H) < 4 / 3 := by
    have hlt : 2 / H < 2.5 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h25 : Real.logb 2 2.5 < 4 / 3 := by
      rw [Real.logb, div_lt_iff₀ hl2]
      have : 3 * Real.log 2.5 < 4 * Real.log 2 := by
        have := Real.log_lt_log (by norm_num) (show (2.5:ℝ) ^ 3 < 2 ^ 4 by norm_num)
        rw [Real.log_pow, Real.log_pow] at this; push_cast at this; linarith
      linarith
    have := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) hlt
    linarith
  have hL0 : 0 < Real.logb 2 (2 / H) := by
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ (by linarith)]; linarith
  rw [div_le_iff₀ (by positivity)] at h4
  nlinarith

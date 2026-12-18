-- Prove2me | solution 1 for ChoresWMMS.claim_8_cost_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:09:00.319967+00:00
-- url     : https://prove2.me/submissions/baec41cd-504c-4c63-b440-b6c3a86d42c3

import Mathlib.Analysis.SpecialFunctions.Log.Base

theorem solution :
    (∀ (wr ws : ℝ) (d : ℕ), 0 < ws → wr = 2 ^ d * ws →
      wr - ws = (2 ^ d - 1) * ws ∧
      (d : ℝ) * ws ≤ wr - ws ∧
      (Real.logb 2 (wr / ws) - 1) * ws ≤ wr - ws) ∧
    ¬ (∀ (wr ws : ℝ) (d : ℕ), 0 < ws → wr = 2 ^ d * ws →
      wr - ws = (Real.logb 2 (wr / ws) - 1) * ws) := by
  have hlog : ∀ (wr ws : ℝ) (d : ℕ), 0 < ws → wr = 2 ^ d * ws → Real.logb 2 (wr / ws) = d := by
    intro wr ws d hs h
    rw [h, mul_div_assoc, div_self hs.ne', mul_one, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  refine ⟨fun wr ws d hs h => ?_, fun H => ?_⟩
  · have hdn : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hd : (d : ℝ) + 1 ≤ 2 ^ d := by exact_mod_cast hdn
    have hm := mul_le_mul_of_nonneg_right hd hs.le
    refine ⟨by rw [h]; ring, ?_, ?_⟩
    · rw [h]; nlinarith
    · rw [hlog wr ws d hs h, h]; nlinarith
  · have := H 2 1 1 (by norm_num) (by norm_num)
    rw [hlog 2 1 1 (by norm_num) (by norm_num)] at this
    norm_num at this

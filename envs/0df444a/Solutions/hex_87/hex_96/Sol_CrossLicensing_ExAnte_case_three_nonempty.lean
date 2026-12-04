-- Prove2me | solution 1 for CrossLicensing.ExAnte.case_three_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T17:40:15.598989+00:00
-- url     : https://prove2.me/submissions/945f17c0-ca8c-49e1-9132-bb659ffd9ff1

import Definitions.hex_0e.hex_18.Def_CrossLicensing_ExAnte_Model

open CrossLicensing.ExAnte

lemma khat2_zero_lt_iff (k1 : ℝ) (hk1 : (49 : ℝ) / 144 < k1) :
    khat2 k1 0 < k1 ↔ (7 : ℝ) / 12 < k1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlo : (1.73 : ℝ) < Real.sqrt 3 := by nlinarith
  have hhi : Real.sqrt 3 < 1.75 := by nlinarith
  have hE : 0 < 48 * (2 * Real.sqrt 3 - 3) * k1 - 7 * (4 * Real.sqrt 3 - 7) := by
    nlinarith
  have hk : khat2 k1 0 = 7 * (4 * Real.sqrt 3 - 5) * k1 /
      (48 * (2 * Real.sqrt 3 - 3) * k1 - 7 * (4 * Real.sqrt 3 - 7)) := by
    unfold khat2
    rw [neg_div, ← div_neg]
    congr 1 <;> ring
  rw [hk, div_lt_iff₀ hE]
  have hid : k1 * (48 * (2 * Real.sqrt 3 - 3) * k1 - 7 * (4 * Real.sqrt 3 - 7)) -
      7 * (4 * Real.sqrt 3 - 5) * k1 = (4 * k1 * (2 * Real.sqrt 3 - 3)) * (12 * k1 - 7) := by
    ring
  have hc : 0 < 4 * k1 * (2 * Real.sqrt 3 - 3) := by nlinarith
  constructor
  · intro h
    have : 0 < (4 * k1 * (2 * Real.sqrt 3 - 3)) * (12 * k1 - 7) := by linarith
    have := (pos_iff_pos_of_mul_pos this).mp hc
    linarith
  · intro h
    have : 0 < (4 * k1 * (2 * Real.sqrt 3 - 3)) * (12 * k1 - 7) := mul_pos hc (by linarith)
    linarith

theorem solution (k1 : ℝ) (hk1 : (49 : ℝ) / 144 < k1) :
    (∃ k2 : ℝ, (49 : ℝ) / 144 < k2 ∧ CrossLicensing.ExAnte.khat2 k1 0 ≤ k2 ∧ k2 < k1) ↔
      (7 : ℝ) / 12 < k1 := by
  rw [← khat2_zero_lt_iff k1 hk1]
  constructor
  · rintro ⟨k2, -, h1, h2⟩
    exact lt_of_le_of_lt h1 h2
  · intro h
    refine ⟨max (khat2 k1 0) ((49 / 144 + k1) / 2), ?_, le_max_left _ _, ?_⟩
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact max_lt h (by linarith)

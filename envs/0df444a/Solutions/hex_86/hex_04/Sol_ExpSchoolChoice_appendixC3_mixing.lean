-- Prove2me | solution 1 for ExpSchoolChoice.appendixC3_mixing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:38:21.154256+00:00
-- url     : https://prove2.me/submissions/4c29b229-343c-480e-bc0a-23d6fb58b641

import Definitions.hex_67.hex_2b.Def_ExpSchoolChoice_Calibration
open ExpSchoolChoice
theorem solution :
    (∀ (N : ℕ) (pd τ x : ℝ), 2 ≤ N → pd ≠ 1 →
      (τ = expectedTruthRate N pd x ↔ x = mixingProb N pd τ)) ∧
    (∀ (N : ℕ) (pd τ : ℝ), 2 ≤ N → pd < 1 →
      ((0 ≤ mixingProb N pd τ ∧ mixingProb N pd τ ≤ 1) ↔
        (pd / N + ((N : ℝ) - 1) / N * pd ≤ τ ∧ τ ≤ pd / N + ((N : ℝ) - 1) / N * 1)) ∧
      pd / N + ((N : ℝ) - 1) / N * pd = pd ∧
      pd / N + ((N : ℝ) - 1) / N * 1 = 1 - (1 - pd) / N) ∧
    mixingProb 18 0.29 0.30 = 1189 / 1207 ∧ |mixingProb 18 0.29 0.30 - 0.985| < 0.0005 ∧
    mixingProb 18 0.29 0.50 = 829 / 1207 ∧ |mixingProb 18 0.29 0.50 - 0.687| < 0.0005 ∧
    mixingProb 18 0.29 0.70 = 469 / 1207 ∧ |mixingProb 18 0.29 0.70 - 0.389| < 0.0005 ∧
    mixingProb 18 0.29 0.90 = 109 / 1207 ∧ |mixingProb 18 0.29 0.90 - 0.090| < 0.0005 ∧
    (1 : ℝ) - (1 - 0.29) / 18 = 1729 / 1800 ∧ |(1729 / 1800 : ℝ) - 0.9606| < 0.00005 ∧
    ∀ τ ∈ ({0.30, 0.50, 0.70, 0.90} : Set ℝ), 0.29 ≤ τ ∧ τ ≤ 1 - (1 - 0.29) / 18 := by
  refine ⟨?_, ?_, ?_⟩
  · intro N pd τ x hN hd
    have h : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have d : 1 - pd ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
    unfold mixingProb expectedTruthRate
    constructor <;> intro e <;> field_simp [ne_of_gt (lt_trans zero_lt_one h), ne_of_gt (sub_pos.mpr h), d] at e ⊢ <;> linarith
  · intro N pd τ hN hd
    have h : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hn : (0:ℝ) < N := lt_trans zero_lt_one h
    have den := mul_pos (sub_pos.mpr h) (sub_pos.mpr hd)
    have low : pd / N + ((N:ℝ)-1)/N*pd = pd := by field_simp; ring
    have high : pd / N + ((N:ℝ)-1)/N*1 = (pd + (N-1))/N := by ring
    refine ⟨?_, low, ?_⟩
    · rw [low, high, le_div_iff₀ hn]
      unfold mixingProb
      rw [le_div_iff₀ den, div_le_iff₀ den]
      have cmp : pd ≤ τ ↔ pd * N ≤ τ * N := (mul_le_mul_iff_left₀ hn).symm
      rw [cmp]
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> nlinarith [mul_pos hn (show (0:ℝ) < 1 by norm_num)]
    · rw [high]; field_simp; ring
  · norm_num [mixingProb, abs_lt, Set.mem_insert_iff, Set.mem_singleton_iff]

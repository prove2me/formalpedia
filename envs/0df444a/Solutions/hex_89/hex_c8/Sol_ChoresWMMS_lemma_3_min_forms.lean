-- Prove2me | solution 1 for ChoresWMMS.lemma_3_min_forms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:27:18.669151+00:00
-- url     : https://prove2.me/submissions/7fbf2147-d669-4df7-b6d8-b222349a7b15

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

open ChoresWMMS in
theorem solution (α : ℝ) (hα : 1 ≤ α) :
    (α ≤ Real.sqrt 2 + 1 →
      min (1 + 1 / (2 * α)) (1 / 2 + α / 2) = ChoresWMMS.twoAgentFormula α) ∧
    (Real.sqrt 2 + 1 < α →
      min (1 + 1 / α) (α / 2) = ChoresWMMS.twoAgentFormula α) := by
  have s5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have s3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have p5 := Real.sqrt_nonneg 5
  have p2 := Real.sqrt_nonneg 2
  have p3 := Real.sqrt_nonneg 3
  have hapos : 0 < α := by linarith
  -- golden ratio `φ = (√5+1)/2` satisfies `φ² = φ + 1`
  have key1 : 1 / 2 + α / 2 ≤ 1 + 1 / (2 * α) ↔ α ^ 2 - α - 1 ≤ 0 := by
    rw [show 1 + 1 / (2 * α) = (2 * α + 1) / (2 * α) by field_simp]
    rw [show 1 / 2 + α / 2 = (α + 1) / 2 by ring]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    constructor <;> intro h <;> nlinarith
  have key2 : α / 2 ≤ 1 + 1 / α ↔ α ^ 2 - 2 * α - 2 ≤ 0 := by
    rw [show 1 + 1 / α = (α + 1) / α by field_simp]
    rw [div_le_div_iff₀ (by norm_num) hapos]
    constructor <;> intro h <;> nlinarith
  have key1' : 1 + 1 / (2 * α) ≤ 1 / 2 + α / 2 ↔ 0 ≤ α ^ 2 - α - 1 := by
    rw [show 1 + 1 / (2 * α) = (2 * α + 1) / (2 * α) by field_simp]
    rw [show 1 / 2 + α / 2 = (α + 1) / 2 by ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    constructor <;> intro h <;> nlinarith
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold twoAgentFormula
    split_ifs with h1 h2
    · have : α ^ 2 - α - 1 ≤ 0 := by nlinarith
      exact min_eq_right (key1.2 this)
    · have : 0 ≤ α ^ 2 - α - 1 := by nlinarith
      have e : min (1 + 1 / (2 * α)) (1 / 2 + α / 2) = 1 + 1 / (2 * α) :=
        min_eq_left (key1'.2 this)
      exact e
    · have he : α = Real.sqrt 2 + 1 := le_antisymm h (not_lt.1 h2)
      have : 0 ≤ α ^ 2 - α - 1 := by rw [he]; nlinarith
      rw [min_eq_left (key1'.2 this), he]
      have h3 : Real.sqrt 2 + 1 ≠ 0 := by positivity
      field_simp
      nlinarith
    · exfalso
      have : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
  · unfold twoAgentFormula
    have hφ : ¬ α < (Real.sqrt 5 + 1) / 2 := by
      intro hc
      have : Real.sqrt 5 < 3 := by nlinarith
      nlinarith
    rw [if_neg hφ, if_neg (by linarith)]
    split_ifs with h3
    · -- √2+1 < α < √3+1 : α² - 2α - 2 < 0
      have : α ^ 2 - 2 * α - 2 ≤ 0 := by nlinarith
      exact min_eq_right (key2.2 this)
    · have : 0 ≤ α ^ 2 - 2 * α - 2 := by nlinarith
      apply min_eq_left
      rw [show 1 + 1 / α = (α + 1) / α by field_simp, div_le_div_iff₀ hapos (by norm_num)]
      nlinarith

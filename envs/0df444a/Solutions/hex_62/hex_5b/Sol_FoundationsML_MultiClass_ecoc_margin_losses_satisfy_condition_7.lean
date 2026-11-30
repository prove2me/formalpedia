-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_margin_losses_satisfy_condition_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:50:22.321821+00:00
-- url     : https://prove2.me/submissions/3e2fc0f0-a3b7-467a-93c3-d021dc240ab1

import Mathlib

theorem solution :
    (∀ L : ℝ → ℝ, ConvexOn ℝ Set.univ L → 0 < L 0 → ∀ z : ℝ, (L z + L (-z)) / 2 ≥ L 0 ∧ L 0 > 0) ∧
    (∀ z : ℝ, (max 0 (1 - z) + max 0 (1 - -z)) / 2 ≥ max 0 (1 - 0) ∧ max (0 : ℝ) (1 - 0) > 0) ∧
    (∀ z : ℝ, (Real.exp (-z) + Real.exp (- -z)) / 2 ≥ Real.exp (-0) ∧ Real.exp (-0) > 0) ∧
    (∀ z : ℝ, ((1 - z) ^ 2 + (1 - -z) ^ 2) / 2 ≥ (1 - 0) ^ 2 ∧ ((1 : ℝ) - 0) ^ 2 > 0) ∧
    (∀ z : ℝ, (Real.log (1 + Real.exp (-2 * z)) + Real.log (1 + Real.exp (-2 * -z))) / 2 ≥
        Real.log (1 + Real.exp (-2 * 0)) ∧ Real.log (1 + Real.exp (-2 * 0)) > 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L hL h0 z
    refine ⟨?_, h0⟩
    have := hL.2 (Set.mem_univ z) (Set.mem_univ (-z)) (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    have e : (1 / 2 : ℝ) * z + 1 / 2 * -z = 0 := by ring
    rw [e] at this
    linarith
  · intro z
    refine ⟨?_, by norm_num⟩
    have h1 := le_max_right 0 (1 - z)
    have h2 := le_max_right 0 (1 - -z)
    have h3 : max (0:ℝ) (1 - 0) = 1 := by norm_num
    rw [h3]
    linarith
  · intro z
    refine ⟨?_, Real.exp_pos _⟩
    have h1 := Real.add_one_le_exp (-z)
    have h2 := Real.add_one_le_exp (- -z)
    simp only [neg_zero, Real.exp_zero]
    linarith
  · intro z
    refine ⟨?_, by norm_num⟩
    nlinarith [sq_nonneg z]
  · intro z
    have hl2 : Real.log (1 + Real.exp (-2 * 0)) = Real.log 2 := by norm_num
    rw [hl2]
    refine ⟨?_, Real.log_pos (by norm_num)⟩
    have ha := Real.exp_pos (-2 * z)
    have hb := Real.exp_pos (-2 * -z)
    have hprod : Real.exp (-2 * z) * Real.exp (-2 * -z) = 1 := by
      rw [← Real.exp_add]; simp
    have hge : (4 : ℝ) ≤ (1 + Real.exp (-2 * z)) * (1 + Real.exp (-2 * -z)) := by
      nlinarith [sq_nonneg (Real.exp (-2 * z) - Real.exp (-2 * -z))]
    have := Real.log_le_log (by norm_num) hge
    rw [Real.log_mul (by positivity) (by positivity)] at this
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith

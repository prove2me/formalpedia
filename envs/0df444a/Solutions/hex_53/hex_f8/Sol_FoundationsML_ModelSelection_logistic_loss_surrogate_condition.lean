-- Prove2me | solution 1 for FoundationsML.ModelSelection.logistic_loss_surrogate_condition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:18:11.395211+00:00
-- url     : https://prove2.me/submissions/f8c65312-d469-4f78-85c8-ed4beedcbbbb

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Theorems.hex_90.hex_e0.Thm_FoundationsML_ModelSelection_binEntropy_le_log_two_sub_sq

open FoundationsML.ModelSelection in
theorem solution {X : Type*} (η : X → ℝ) (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ)
    (hmin : ∀ v, PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x u ≤
      PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x v) :
    |BayesScore η x| ^ (2 : ℝ) ≤ (1 / Real.sqrt 2) ^ (2 : ℝ) *
      (PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x 0 -
        PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x u) := by
  obtain ⟨h0, h1⟩ := hη
  have hmono : ∀ a b : ℝ, a < b → Real.logb 2 (1 + Real.exp a) < Real.logb 2 (1 + Real.exp b) :=
    fun a b hab => Real.logb_lt_logb (by norm_num) (by positivity)
      (by have := Real.exp_lt_exp.2 hab; linarith)
  simp only [PhiLossPointwise, BayesScore] at hmin ⊢
  rw [Real.rpow_two, Real.rpow_two, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [neg_zero, Real.exp_zero]
  set a := η x
  rcases eq_or_lt_of_le h0 with ha | ha
  · exfalso
    have := hmin (u - 1)
    rw [← ha] at this
    have := hmono (u - 1) u (by linarith)
    linarith
  rcases eq_or_lt_of_le h1 with hb | hb
  · exfalso
    have := hmin (u + 1)
    rw [hb] at this
    have := hmono (-(u + 1)) (-u) (by linarith)
    linarith
  have hb' : 0 < 1 - a := by linarith
  have hv := hmin (Real.log a - Real.log (1 - a))
  have e1 : 1 + Real.exp (Real.log a - Real.log (1 - a)) = (1 - a)⁻¹ := by
    rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb']; field_simp; ring
  have e2 : 1 + Real.exp (-(Real.log a - Real.log (1 - a))) = a⁻¹ := by
    rw [neg_sub, Real.exp_sub, Real.exp_log ha, Real.exp_log hb']; field_simp; ring
  rw [e1, e2] at hv
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have eH : a * Real.logb 2 a⁻¹ + (1 - a) * Real.logb 2 (1 - a)⁻¹ =
      Real.binEntropy a / Real.log 2 := by
    simp only [Real.logb, Real.binEntropy]; field_simp
  rw [eH] at hv
  have hent := binEntropy_le_log_two_sub_sq a ⟨h0, h1⟩
  have e0 : Real.logb 2 (1 + 1) = 1 := by norm_num
  rw [e0]
  have hq : Real.binEntropy a / Real.log 2 ≤ 1 - 2 * (a - 1 / 2) ^ 2 / Real.log 2 := by
    rw [div_le_iff₀ hl2, sub_mul, div_mul_cancel₀ _ hl2.ne']; linarith
  have hq2 : 2 * (a - 1 / 2) ^ 2 ≤ 2 * (a - 1 / 2) ^ 2 / Real.log 2 := by
    rw [le_div_iff₀ hl2]; nlinarith [sq_nonneg (a - 1 / 2)]
  nlinarith

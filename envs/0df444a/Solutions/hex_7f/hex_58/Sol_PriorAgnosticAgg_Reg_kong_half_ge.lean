-- Prove2me | solution 1 for PriorAgnosticAgg.Reg_kong_half_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:22:40.288698+00:00
-- url     : https://prove2.me/submissions/c1239474-f6e0-46ef-829c-d6a1c93da392

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two
import Theorems.hex_98.hex_6b.Thm_PriorAgnosticAgg_binRegret_le_RegM_mean

universe u
namespace PriorAgnosticAgg
open MeasureTheory

theorem kong_half_eq_fAlpha_one (μ x₁ x₂ : ℝ) (h₁ : x₁ ∈ Set.Ioo (0:ℝ) 1) (h₂ : x₂ ∈ Set.Ioo (0:ℝ) 1) :
    (1 - μ) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ + μ ^ (2 * (0.5:ℝ) - 1) * (1 - x₁) * (1 - x₂))
      = fAlpha 1 x₁ x₂ := by
  obtain ⟨a0, a1⟩ := h₁; obtain ⟨b0, b1⟩ := h₂
  have e : (2 * (0.5:ℝ) - 1) = 0 := by norm_num
  unfold fAlpha
  rw [if_neg (by intro h; rcases h with h | h <;> linarith [h.1, h.2]),
    if_neg (by intro h; rcases h with h | h <;> linarith),
    if_neg (by intro h; rcases h with h | h <;> linarith), e, Real.rpow_zero, Real.rpow_zero,
    Real.rpow_one, Real.rpow_one]
  have : 0 < 1 - x₁ := by linarith
  have : 0 < 1 - x₂ := by linarith
  field_simp

lemma binRegret_kong_half_ge (μ : ℝ) :
    (0.04179 : ℝ) ≤ binRegret (fun x₁ x₂ =>
        (1 - μ) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ + μ ^ (2 * (0.5:ℝ) - 1) * (1 - x₁) * (1 - x₂)))
      (29/100) 1 (14/25) (21/100) 1 (21/100) 1 := by
  have e : (2 * (0.5:ℝ) - 1) = 0 := by norm_num
  simp only [e, Real.rpow_zero, one_mul]
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]

theorem Reg_kong_half_ge :
    ((0.04179 : ℝ) : EReal) ≤ RegCI.{u} (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * (0.5:ℝ) - 1) * (1 - x₁) * (1 - x₂))) ∧
    ((0.04179 : ℝ) : EReal) ≤ RegM.{u} (fun P₁ _ => fun x₁ x₂ =>
        (1 - ∫ x, x ∂P₁) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ /
        ((1 - ∫ x, x ∂P₁) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ +
          (∫ x, x ∂P₁) ^ (2 * (0.5:ℝ) - 1) * (1 - x₁) * (1 - x₂))) Instance.IsCI := by
  have e : (2 * (0.5:ℝ) - 1) = 0 := by norm_num
  have h11 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hp : IsStatePair (29/100) 1 := ⟨by norm_num, by norm_num, le_refl _⟩
  constructor
  · have hb : (0.04179 : ℝ) ≤ binRegret (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * (0.5:ℝ) - 1) * (1 - x₁) * (1 - x₂)))
        (29/100) 1 (14/25) (21/100) 1 (21/100) 1 := by
      simp only [e, Real.rpow_zero, one_mul]
      unfold binRegret
      simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
      norm_num [wavg]
    refine le_trans (EReal.coe_le_coe_iff.2 hb) (le_trans (binRegret_le_Reg_two _ _ _ hp _ _ _ _ _
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h11 ⟨by norm_num, by norm_num⟩ h11) ?_)
    unfold RegCI Reg
    exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI) =>
      ((regret _ J : ℝ) : EReal)) I hI.1
  · have hb := binRegret_kong_half_ge ((1 - 14/25) * (29/100) + 14/25 * 1)
    refine le_trans (EReal.coe_le_coe_iff.2 hb) (le_trans (binRegret_le_RegM_mean (fun μ x₁ x₂ =>
        (1 - μ) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ /
        ((1 - μ) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ + μ ^ (2 * (0.5:ℝ) - 1) * (1 - x₁) * (1 - x₂)))
        _ _ hp _ _ _ _ _
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h11 ⟨by norm_num, by norm_num⟩ h11) ?_)
    unfold RegM
    exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI) =>
      ((regretM _ J : ℝ) : EReal)) I hI.1

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ((0.04179 : ℝ) : EReal) ≤ RegCI.{u} (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * (0.5:ℝ) - 1) * (1 - x₁) * (1 - x₂))) ∧
    ((0.04179 : ℝ) : EReal) ≤ RegM.{u} (fun P₁ _ => fun x₁ x₂ =>
        (1 - ∫ x, x ∂P₁) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ /
        ((1 - ∫ x, x ∂P₁) ^ (2 * (0.5:ℝ) - 1) * x₁ * x₂ +
          (∫ x, x ∂P₁) ^ (2 * (0.5:ℝ) - 1) * (1 - x₁) * (1 - x₂))) Instance.IsCI :=
  PriorAgnosticAgg.Reg_kong_half_ge

-- Prove2me | solution 1 for PriorAgnosticAgg.fAlphaGamma_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:36:24.936584+00:00
-- url     : https://prove2.me/submissions/0d510df3-6cdf-4ae8-9d5f-176e02964b35

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
import Theorems.hex_91.hex_42.Thm_PriorAgnosticAgg_RegCI_eq_Reg_two_signals
import Theorems.hex_06.hex_b2.Thm_PriorAgnosticAgg_RegM_CI_eq_RegM_two_signals

universe u
namespace PriorAgnosticAgg
open MeasureTheory

lemma fAlpha_isAggFn (α : ℝ) : IsAggFn (fAlpha α) := by
  intro x₁ hx₁ x₂ hx₂
  unfold fAlpha
  split_ifs
  · norm_num
  · norm_num
  · norm_num
  · have h1 : 0 ≤ ((1 - x₁) / x₁) ^ α := Real.rpow_nonneg (div_nonneg (by linarith [hx₁.2])
      (by linarith [hx₁.1])) _
    have h2 : 0 ≤ ((1 - x₂) / x₂) ^ α := Real.rpow_nonneg (div_nonneg (by linarith [hx₂.2])
      (by linarith [hx₂.1])) _
    have h3 : 0 ≤ ((1 - x₁) / x₁) ^ α * ((1 - x₂) / x₂) ^ α := mul_nonneg h1 h2
    constructor
    · positivity
    · rw [div_le_one (by linarith)]; linarith

lemma fAlpha_measurable (α : ℝ) : Measurable (Function.uncurry (fAlpha α)) := by
  unfold fAlpha Function.uncurry
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const
    (Measurable.ite ?_ measurable_const ?_))
  · exact ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd)).union
      ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_snd measurable_const))
  · exact (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  · exact (measurableSet_le measurable_const measurable_fst).union
      (measurableSet_le measurable_const measurable_snd)
  · fun_prop

lemma fAlphaGamma_isAggFn (α γ μ : ℝ) : IsAggFn (fAlphaGamma α γ μ) := by
  intro x₁ hx₁ x₂ hx₂
  unfold fAlphaGamma
  split_ifs with hμ0 hμ1
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h0 : 0 ≤ (μ / (1 - μ)) ^ γ := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
    have h1 : 0 ≤ ((1 - x₁) / x₁) ^ α := Real.rpow_nonneg (div_nonneg (by linarith [hx₁.2])
      (by linarith [hx₁.1])) _
    have h2 : 0 ≤ ((1 - x₂) / x₂) ^ α := Real.rpow_nonneg (div_nonneg (by linarith [hx₂.2])
      (by linarith [hx₂.1])) _
    have h3 : 0 ≤ (μ / (1 - μ)) ^ γ * ((1 - x₁) / x₁) ^ α * ((1 - x₂) / x₂) ^ α :=
      mul_nonneg (mul_nonneg h0 h1) h2
    constructor
    · positivity
    · rw [div_le_one (by linarith)]; linarith

lemma fAlphaGamma_measurable (α γ μ : ℝ) : Measurable (Function.uncurry (fAlphaGamma α γ μ)) := by
  unfold fAlphaGamma Function.uncurry
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const
    (Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const
    (Measurable.ite ?_ measurable_const ?_))))
  · exact MeasurableSet.const _
  · exact MeasurableSet.const _
  · exact ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const measurable_snd)).union
      ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_snd measurable_const))
  · exact (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  · exact (measurableSet_le measurable_const measurable_fst).union
      (measurableSet_le measurable_const measurable_snd)
  · fun_prop

theorem fAlpha_admissible (α : ℝ) :
    IsAggFn (fAlpha α) ∧ Measurable (Function.uncurry (fAlpha α)) ∧
      RegCI.{u} (fAlpha α) = Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.TwoSignals) :=
  ⟨fAlpha_isAggFn α, fAlpha_measurable α,
    RegCI_eq_Reg_two_signals.{u} _ (fAlpha_isAggFn α) (fAlpha_measurable α)⟩

theorem fAlphaGamma_admissible (α γ : ℝ) :
    (∀ μ : ℝ, IsAggFn (fAlphaGamma α γ μ) ∧ Measurable (Function.uncurry (fAlphaGamma α γ μ))) ∧
      RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI
        = RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) (fun I => I.IsCI ∧ I.TwoSignals) :=
  ⟨fun μ => ⟨fAlphaGamma_isAggFn α γ μ, fAlphaGamma_measurable α γ μ⟩,
    RegM_CI_eq_RegM_two_signals.{u} (fAlphaGamma α γ) (fun μ _ => fAlphaGamma_isAggFn α γ μ)
      (fun μ => fAlphaGamma_measurable α γ μ)⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α γ : ℝ) :
    (∀ μ : ℝ, IsAggFn (fAlphaGamma α γ μ) ∧ Measurable (Function.uncurry (fAlphaGamma α γ μ))) ∧
      RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI
        = RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) (fun I => I.IsCI ∧ I.TwoSignals) :=
  PriorAgnosticAgg.fAlphaGamma_admissible α γ

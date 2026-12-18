-- Prove2me | solution 1 for PriorAgnosticAgg.proposition_5_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:11:29.697948+00:00
-- url     : https://prove2.me/submissions/6a0171b0-38bd-4355-b172-d408c459e98e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
import Theorems.hex_42.hex_e6.Thm_PriorAgnosticAgg_ci_regret_le_of_binRegret_le
import Theorems.hex_1c.hex_01.Thm_PriorAgnosticAgg_binRegret_fAlphaGamma_le

universe u
namespace PriorAgnosticAgg
open MeasureTheory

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

lemma prior_mem (I : Instance.{u}) : I.law.real {p | p.1 = true} ∈ Set.Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Bayes plausibility: the mean of expert 1's report law is the prior mean. -/
lemma reportLaw₁_mean (I : Instance.{u}) :
    ∫ x, x ∂I.reportLaw₁ = (1 - I.law.real {p | p.1 = true}) * I.θ₁
      + I.law.real {p | p.1 = true} * I.θ₂ := by
  have hm : I.sigma₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
    (measurable_fst.comp measurable_snd).comap_le
  have hrep : AEMeasurable I.report₁ I.law :=
    ((stronglyMeasurable_condExp (m := I.sigma₁) (μ := I.law) (f := I.theta)).mono hm).measurable.aemeasurable
  rw [Instance.reportLaw₁, integral_map (f := fun x : ℝ => x) hrep aestronglyMeasurable_id]
  show ∫ p, condExp I.sigma₁ I.law I.theta p ∂I.law = _
  rw [integral_condExp hm]
  have hS : MeasurableSet {p : Bool × I.S₁ × I.S₂ | p.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  have hθ : I.theta = fun p => I.θ₁ + (I.θ₂ - I.θ₁) * ({p : Bool × I.S₁ × I.S₂ | p.1 = true}.indicator 1 p) := by
    funext p; unfold Instance.theta stateVal
    by_cases hp : p.1 = true
    · simp [hp]
    · simp [hp, Set.indicator_of_notMem (show p ∉ {p : Bool × I.S₁ × I.S₂ | p.1 = true} from hp)]
  have h1 : Integrable (fun p => (I.θ₂ - I.θ₁) *
      ({p : Bool × I.S₁ × I.S₂ | p.1 = true}.indicator 1 p : ℝ)) I.law :=
    ((integrable_const (1:ℝ)).indicator hS).const_mul _
  rw [hθ, integral_add (integrable_const _) h1, integral_const_mul, integral_indicator_one hS]
  simp; ring

theorem prop53_main :
    RegM.{u} (fun P₁ _ => fAlphaGamma 0.656089 0.498268 (∫ x, x ∂P₁)) Instance.IsCI
      < ((0.0228 : ℝ) : EReal) := by
  refine lt_of_le_of_lt (b := ((0.02279 : ℝ) : EReal)) ?_ (EReal.coe_lt_coe_iff.2 (by norm_num))
  refine iSup₂_le fun I hCI => EReal.coe_le_coe_iff.2 ?_
  show regret (fAlphaGamma 0.656089 0.498268 (∫ x, x ∂I.reportLaw₁)) I ≤ 0.02279
  rw [reportLaw₁_mean]
  exact ci_regret_le_of_binRegret_le _ (fAlphaGamma_isAggFn _ _ _) (fAlphaGamma_measurable _ _ _) I hCI _
    fun _ hu₁ _ hv₁ _ hu₂ _ hv₂ =>
      binRegret_fAlphaGamma_le _ _ _ _ _ _ _ I.hθ.1 I.hθ.2.1 I.hθ.2.2 (prior_mem I) hu₁ hv₁ hu₂ hv₂

end PriorAgnosticAgg

open PriorAgnosticAgg MeasureTheory in
theorem solution :
    RegM.{u} (fun P₁ _ => fAlphaGamma 0.656089 0.498268 (∫ x, x ∂P₁)) Instance.IsCI
      < ((0.0228 : ℝ) : EReal) :=
  prop53_main

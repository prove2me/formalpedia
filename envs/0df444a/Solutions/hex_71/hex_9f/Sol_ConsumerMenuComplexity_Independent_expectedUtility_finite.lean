-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.expectedUtility_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:59:05.788134+00:00
-- url     : https://prove2.me/submissions/7c40ac3b-3624-474b-be8e-98de82c83860

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped NNReal ENNReal

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics

theorem solution (D₁ D₂ : Measure ℝ≥0) [IsProbabilityMeasure D₁]
    [IsProbabilityMeasure D₂]
    (h₁ : Integrable (fun v : ℝ≥0 => (v : ℝ)) D₁) (h₂ : Integrable (fun v : ℝ≥0 => (v : ℝ)) D₂)
    (M : Mechanism) (hM : Admissible M) :
    Integrable (fun p : ℝ≥0 × ℝ≥0 => utility M (typeAt p.1 p.2)) (D₁.prod D₂) ∧
    expectedUtility (productLaw D₁ D₂) M =
      ((∫ p, utility M (typeAt p.1 p.2) ∂(D₁.prod D₂) : ℝ) : EReal) ∧
    (∀ i, 0 ≤ supply (productLaw D₁ D₂) M i ∧ supply (productLaw D₁ D₂) M i ≤ 1) := by
  have hmeas : Measurable (fun p : ℝ≥0 × ℝ≥0 => utility M (typeAt p.1 p.2)) :=
    (measurable_utility hM).comp measurable_typeAt
  have hint : Integrable (fun p : ℝ≥0 × ℝ≥0 => utility M (typeAt p.1 p.2)) (D₁.prod D₂) := by
    have hb : Integrable (fun p : ℝ≥0 × ℝ≥0 => (p.1 : ℝ) + (p.2 : ℝ)) (D₁.prod D₂) :=
      (h₁.comp_fst D₂).add (h₂.comp_snd D₁)
    refine hb.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (utility_nonneg hM _)]
    simpa using utility_le hM (typeAt p.1 p.2)
  refine ⟨hint, ?_, ?_⟩
  · unfold expectedUtility productLaw
    rw [lintegral_map (f := fun v => ENNReal.ofReal (utility M v))
      (ENNReal.measurable_ofReal.comp (measurable_utility hM)) measurable_typeAt]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (fun p => utility_nonneg hM _))]
    rw [EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg (fun p => utility_nonneg hM _))]
  · intro i
    constructor
    · exact integral_nonneg (fun v => q_nonneg hM v i)
    · have := integral_mono_of_nonneg (μ := productLaw D₁ D₂) (f := fun v => M.q v i)
        (g := fun _ => (1:ℝ))
        (Filter.Eventually.of_forall (fun v => q_nonneg hM v i)) (integrable_const 1)
        (Filter.Eventually.of_forall (fun v => q_le_one hM v i))
      simpa [supply] using this

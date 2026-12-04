-- Prove2me | solution 1 for stoppedExcursionSplitIntensityWithExactKillingRateV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:52:28.378212+00:00
-- url     : https://prove2.me/submissions/2aba8c23-190e-42a4-af32-a18b9afe5f8b

import Theorems.hex_60.hex_c4.Thm_stoppedExcursionTerminalIntensityFromMarkLawV9
import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (hTerm : Measurable term) (q : ℝ) (hq : 0 ≤ q) (hSurv : SurvivalLaw P life q)
    (hTerminal : ∀ᵐ w ∂P, if life w = ⊤ then term w = none else
      ∃ m : ExcursionMarkV2, term w = some m ∧ excursionLifetimeV2 m = ⊤)
    (μ : Measure ExcursionMarkV2) [SigmaFinite μ]
    (hμ : μ {z | excursionLifetimeV2 z = ⊤} = 0) :
    let I := {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤}
    ∃ ν : Measure ExcursionMarkV2, IsFiniteMeasure ν ∧ SigmaFinite (μ+ν) ∧
      (μ+ν) I = ENNReal.ofReal q ∧ (μ+ν).restrict I = ν ∧
      (μ+ν).restrict Iᶜ = μ ∧
      ∀ B : Set ExcursionMarkV2, MeasurableSet B →
        ν B = ENNReal.ofReal q * P {w | term w ∈ Option.some '' B} := by
  let I := {z : ExcursionMarkV2 | excursionLifetimeV2 z = ⊤}
  have hζ : Measurable excursionLifetimeV2 := by
    letI : MeasurableSpace (Option NNReal) := Kyprianou.Ch06.instMeasurableOptionExcursionV2
    exact measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)
  have hi : MeasurableSet I := hζ (measurableSet_singleton ⊤)
  obtain ⟨ν,hν,houtside,hB⟩ := stoppedExcursionTerminalIntensityFromMarkLawV9
    P life term hTerm q hq hSurv hTerminal excursionSomeMeasurableEmbeddingV9 hi
  haveI : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.ofReal_lt_top⟩
  have hf : ν Iᶜ = 0 := houtside
  have h₁ : ν.restrict I = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hf)
  have h₂ : μ.restrict Iᶜ = μ := Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (by change μ Iᶜᶜ = 0; simpa only [compl_compl] using hμ))
  have hνI : ν I = ENNReal.ofReal q := by
    have e := measure_add_measure_compl (μ := ν) hi
    rwa [hf,add_zero,hν] at e
  refine ⟨ν,inferInstance,inferInstance,?_,?_,?_,hB⟩
  · change (μ+ν) I = _
    rw [Measure.add_apply,hμ,zero_add,hνI]
  · change (μ+ν).restrict I = _
    rw [Measure.restrict_add,Measure.restrict_eq_zero.mpr hμ,zero_add,h₁]
  · change (μ+ν).restrict Iᶜ = _
    rw [Measure.restrict_add,Measure.restrict_eq_zero.mpr hf,add_zero,h₂]

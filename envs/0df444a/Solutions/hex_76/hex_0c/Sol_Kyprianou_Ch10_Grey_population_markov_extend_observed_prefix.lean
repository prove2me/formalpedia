-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_markov_extend_observed_prefix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:16:08.549238+00:00
-- url     : https://prove2.me/submissions/c728fd20-11b4-4241-aaae-8278b5b82049

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_53.hex_fd.Thm_Kyprianou_Ch10_Grey_actual_population_transition_kernel
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω A : Type} [m : MeasurableSpace Ω] [MeasurableSpace A]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (x s t : Time) (F : Ω → A) (f : A → Mass)
    (hF : @Measurable Ω A (naturalPast Y s) inferInstance F)
    (hf : Measurable f) (he : ∀ w, Y.process s w = f (F w)) :
    ∃ K : Kernel A Mass, (∀ a, K a = extendedTransition Y t (f a)) ∧
      (Y.law x).map (fun w => (F w,Y.process (s+t) w)) =
        (Y.law x).map F ⊗ₘ K := by
  letI := Y.probability x
  let K : Kernel A Mass := ⟨fun a => extendedTransition Y t (f a),
    (Kyprianou.Ch10.Grey.actual_population_transition_kernel Y hB t).comp hf⟩
  letI : IsMarkovKernel K := ⟨fun a => by
    change IsProbabilityMeasure (extendedTransition Y t (f a))
    by_cases hz : f a = ⊤
    · rw [extendedTransition,if_pos hz]; infer_instance
    · letI := Y.probability (f a).toNNReal
      simpa [extendedTransition,hz,transition] using
        (Measure.isProbabilityMeasure_map (μ := Y.law (f a).toNNReal) (Y.measurable_coordinate t).aemeasurable)⟩
  have hFm : Measurable F := hF.mono ((Kyprianou.Ch10.Grey.population_natural_past Y).2.1 s) le_rfl
  refine ⟨K,fun _ => rfl,?_⟩
  change (Y.law x).map (fun w => (F w,Y.process (s+t) w)) = (Y.law x).map F ⊗ₘ K
  apply Measure.ext_prod
  intro B C hBm hCm
  rw [Measure.map_apply (hFm.prodMk (Y.measurable_coordinate (s+t))) (hBm.prod hCm),
    Measure.compProd_apply_prod hBm hCm, Measure.restrict_map hFm hBm,
    lintegral_map (K.measurable_coe hCm) hFm]
  rw [show (fun w => (F w,Y.process (s+t) w)) ⁻¹' (B ×ˢ C) =
      F ⁻¹' B ∩ {w | Y.process (s+t) w ∈ C} by rfl]
  change _ = ∫⁻ w in F ⁻¹' B, extendedTransition Y t (f (F w)) C ∂Y.law x
  simpa only [he] using hM s t x (F ⁻¹' B) C (hF hBm) hCm

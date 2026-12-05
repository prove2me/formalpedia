-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positive_time_clock_difference_hit_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:38:06.92964+00:00
-- url     : https://prove2.me/submissions/4629a261-87c6-4b66-a2e7-002fff9c28ed

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_e5.hex_0a.Thm_universalRawPathPositivePointCandidateV1
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_79.hex_f9.Thm_Kyprianou_Ch08_StageB_time_minus_levy_clock_is_levy

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch03 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- A common raw Lévy clock law determines the probability that
the time-minus-clock process visits zero at a positive time. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X Y : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y P)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hLaw : P.map (fun w t => X t w) = P.map (fun w t => Y t w)) :
    P {w | hitNegative (fun t w => (t : ℝ) - X t w) 0 w ≠ ⊤} =
      P {w | hitNegative (fun t w => (t : ℝ) - Y t w) 0 w ≠ ⊤} := by
  obtain ⟨J, hJ, _, hExact⟩ := universalRawPathPositivePointCandidateV1
  let A : Set (ℝ≥0 → ℝ) :=
    {f | J (0, fun t => (t : ℝ) - f t) ≠ ⊤}
  have hAm : MeasurableSet A := by
    have hQ : Measurable (fun f : ℝ≥0 → ℝ => fun t : ℝ≥0 => (t : ℝ) - f t) := by
      apply measurable_pi_lambda
      intro t
      exact measurable_const.sub (measurable_pi_apply t)
    have hJA : Measurable (fun f : ℝ≥0 → ℝ => J (0, fun t => (t : ℝ) - f t)) :=
      hJ.comp (measurable_const.prodMk hQ)
    exact (measurableSet_eq_fun hJA measurable_const).compl
  have hE (Z : ℝ≥0 → Ω → ℝ) (hZ : IsLevyProcess Z P) (hZm : ∀ t, Measurable (Z t)) :
      P {w | hitNegative (fun t w => (t : ℝ) - Z t w) 0 w ≠ ⊤} =
        P ((fun w t => Z t w) ⁻¹' A) := by
    let W : ℝ≥0 → Ω → ℝ := fun t w => (t : ℝ) - Z t w
    have hW : IsLevyProcess W P := time_minus_levy_clock_is_levy P Z hZ
    obtain ⟨F, hF⟩ := completedNaturalFiltrationExistsV1 P W
      (fun t => measurable_const.sub (hZm t))
    have hFC := completedNaturalLevyFiltrationRightContinuous P W hW F hF
    have hRc : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => W u w) (Ici t) t :=
      hW.cadlag_ae.mono fun _ hw t => (hw t).1
    have hAe := hExact P F W hW hF hFC hRc 0
    apply measure_congr
    filter_upwards [hAe] with w hw
    have he : hitNegative W 0 w = firstHittingTime W {0} w := by
      unfold hitNegative firstHittingTime
      apply congrArg sInf
      ext u
      simp only [mem_setOf_eq, mem_image, mem_singleton_iff, neg_zero]
      aesop
    change (hitNegative W 0 w ≠ ⊤) = (J (0, fun t => W t w) ≠ ⊤)
    rw [he, hw]
  rw [hE X hX hXm, hE Y hY hYm,
    ← Measure.map_apply (measurable_pi_lambda _ hXm) hAm,
    ← Measure.map_apply (measurable_pi_lambda _ hYm) hAm, hLaw]

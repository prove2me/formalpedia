-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_population_transition_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:57:38.554623+00:00
-- url     : https://prove2.me/submissions/b44e8893-ff1b-467d-bce9-cb783021890b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_6e.hex_ad.Thm_Kyprianou_Ch10_Grey_branching_transition_has_monotone_tails
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hY : HasBranching Y) (t : Time) :
    Measurable (extendedTransition Y t) := by
  classical
  let K := extendedTransition Y t
  letI hP (x : Mass) : IsProbabilityMeasure (K x) := by
    by_cases hx : x = ⊤
    · rw [show K x = Measure.dirac (⊤ : Mass) by simp [K,extendedTransition,hx]]
      infer_instance
    · haveI := Y.probability x.toNNReal
      have hm : IsProbabilityMeasure (transition Y t x.toNNReal) :=
        Measure.isProbabilityMeasure_map (Y.measurable_coordinate t).aemeasurable
      simpa [K,extendedTransition,hx] using hm
  apply Measurable.measure_of_isPiSystem (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi Mass))
    isPiSystem_Ioi
  · rintro _ ⟨b,rfl⟩
    have hM := (Kyprianou.Ch10.Grey.branching_transition_has_monotone_tails Y hY t b).measurable
    have hs : (fun x => K x (Ioi b)) = fun x : Mass =>
        if x = ⊤ then Measure.dirac (⊤ : Mass) (Ioi b) else transition Y t x.toNNReal (Ioi b) := by
      funext x
      by_cases hx : x = ⊤ <;> simp [K,extendedTransition,hx]
    rw [hs]
    exact Measurable.ite (measurableSet_singleton _) measurable_const (hM.comp ENNReal.measurable_toNNReal)
  · have hs : (fun x : Mass => K x univ) = fun _ => (1 : Mass) := by funext x; exact measure_univ
    rw [hs]
    exact measurable_const

-- Prove2me | solution 1 for Kyprianou.Ch06.pairClockEventIndependenceOfRectanglesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:14:09.798054+00:00
-- url     : https://prove2.me/submissions/3b1b49b3-381e-4569-96ea-f52547690be9

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Theorems.hex_ae.hex_61.Thm_Kyprianou_Ch06_competingClockUpperRectangleMeasureExt

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Extend upper-rectangle independence of an event to every Borel set of clock pairs. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f g : Omega → WithTop NNReal) (D : Set Omega)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hD : MeasurableSet D)
    (h : ∀ S T : Set (WithTop NNReal),
      (S = univ ∨ ∃ s : WithTop NNReal, S = Ioi s) →
      (T = univ ∨ ∃ t : WithTop NNReal, T = Ioi t) →
      P ({w | f w ∈ S ∧ g w ∈ T} ∩ D) =
        P {w | f w ∈ S ∧ g w ∈ T} * P D) :
    ∀ U : Set (WithTop NNReal × WithTop NNReal), MeasurableSet U →
      P ({w | (f w, g w) ∈ U} ∩ D) =
        P {w | (f w, g w) ∈ U} * P D := by
  let k : Omega → WithTop NNReal × WithTop NNReal := fun w => (f w, g w)
  have hk : AEMeasurable k P := hf.prodMk hg
  have heq : (P.restrict D).map k = P D • P.map k := by
    apply Kyprianou.Ch06.competingClockUpperRectangleMeasureExt
    intro S T hS hT
    have hs : MeasurableSet S := by
      rcases hS with rfl | ⟨s,rfl⟩
      · exact MeasurableSet.univ
      · exact measurableSet_Ioi
    have ht : MeasurableSet T := by
      rcases hT with rfl | ⟨t,rfl⟩
      · exact MeasurableSet.univ
      · exact measurableSet_Ioi
    rw [Measure.map_apply_of_aemeasurable hk.restrict (hs.prod ht),
      Measure.restrict_apply' hD, Measure.smul_apply,
      Measure.map_apply_of_aemeasurable hk (hs.prod ht)]
    exact (h S T hS hT).trans (mul_comm _ _)
  intro U hU
  have he := congrArg (fun m : Measure (WithTop NNReal × WithTop NNReal) => m U) heq
  rw [Measure.map_apply_of_aemeasurable hk.restrict hU,
    Measure.restrict_apply' hD, Measure.smul_apply,
    Measure.map_apply_of_aemeasurable hk hU] at he
  exact he.trans (mul_comm _ _)

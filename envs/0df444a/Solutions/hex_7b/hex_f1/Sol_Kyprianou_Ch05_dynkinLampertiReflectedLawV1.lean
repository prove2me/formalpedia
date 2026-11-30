-- Prove2me | solution 1 for Kyprianou.Ch05.dynkinLampertiReflectedLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:55:27.329443+00:00
-- url     : https://prove2.me/submissions/98bc06e0-e0e2-43f3-9c69-312ebd98ce8a

import Theorems.hex_4f.hex_69.Thm_Kyprianou_Ch05_dynkinLampertiDensityProbabilityV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

/-- Reflected and swapped Dynkin-Lamperti law is a non-Dirac probability. -/
theorem solution (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1) :
    let D := ((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2))
    let M := D.map (fun p : Real × Real => (1-p.2,p.1))
    IsProbabilityMeasure M ∧ ¬∃ z : Real × Real, M = Measure.dirac z := by
  dsimp only
  let D := ((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2))
  let T : Real × Real → Real × Real := fun p => (1-p.2,p.1)
  have hm : Measurable T := by fun_prop
  haveI : IsProbabilityMeasure D := dynkinLampertiDensityProbabilityV1 alpha ha hb
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable,?_⟩
  rintro ⟨z,hz⟩
  have he : T ⁻¹' ({z} : Set (Real × Real)) = ({(z.2,1-z.1)} : Set (Real × Real)) := by
    ext p
    change (1-p.2,p.1) ∈ ({z} : Set (Real × Real)) ↔ p ∈ ({(z.2,1-z.1)} : Set (Real × Real))
    simp only [mem_singleton_iff,Prod.ext_iff]
    constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩
  have hzero : D.map T ({z} : Set (Real × Real)) = 0 := by
    rw [Measure.map_apply hm (measurableSet_singleton z),he]
    exact measure_singleton _
  rw [hz,Measure.dirac_apply_of_mem (mem_singleton z)] at hzero
  exact one_ne_zero hzero

-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.vectorLevySourceToPublished
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:56:07.059495+00:00
-- url     : https://prove2.me/submissions/b4620f6a-676c-4fb2-ba1f-4481a4fbc2b2

import Definitions.hex_b8.hex_3b.Def_Kyprianou_Ch06_VectorLevyProcess
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_b5.hex_1b.Thm_Kyprianou_Ch06_Bridges_genericWeakGridIndependence
import Theorems.hex_8e.hex_09.Thm_Kyprianou_Ch06_Bridges_genericLevyOfWeakGrid
import Mathlib.Topology.ContinuousOn
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Assemble the vector process using joint, rather than coordinatewise, increments. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (d : Nat)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → (Fin d → ℝ))
    (h : Kyprianou.Ch06.IsVectorLevyProcess d P X) :
    ProbabilityTheory.IsLevyProcess (fun t w => if t = 0 then 0 else X t w) P := by
  rcases h with ⟨hm,hz,hl,hi,hr⟩
  have hweak := Kyprianou.Ch06.Bridges.genericWeakGridIndependence P X measure_univ hi
  have hpath : ∀ᵐ w ∂P, ∀ t : NNReal,
      ContinuousWithinAt (fun u : NNReal => X u w) (Ici t) t ∧
      (t = 0 ∨ ∃ l : Fin d → ℝ, Tendsto (fun u : NNReal => X u w)
        (nhdsWithin t (Iio t)) (nhds l)) := by
    filter_upwards [hr] with w hw
    intro t
    refine ⟨continuousWithinAt_pi.mpr (fun i => (hw i t).1),?_⟩
    by_cases ht : t = 0
    · exact Or.inl ht
    · right
      have hi' (i : Fin d) : ∃ l : ℝ, Tendsto (fun u : NNReal => X u w i)
          (nhdsWithin t (Iio t)) (nhds l) := (hw i t).2.resolve_left ht
      choose l hl' using hi'
      exact ⟨l,tendsto_pi_nhds.mpr hl'⟩
  exact Kyprianou.Ch06.Bridges.genericLevyOfWeakGrid P X hm hz hl hweak hpath

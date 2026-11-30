-- Prove2me | solution 1 for Kyprianou.Ch05.creepingProbabilityRangeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:13:02.271804+00:00
-- url     : https://prove2.me/submissions/e81595ae-d653-466c-b2c1-60cc121695c2

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- A probability of any event has extended mass at most one, and its finite real conversion belongs to the unit interval. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal) (x : ℝ) :
    0 ≤ creepingProbability P Y death x ∧ creepingProbability P Y death x ≤ 1 := by
  unfold creepingProbability
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  have hle : P {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0} ≤ 1 := by
    calc
      _ ≤ P univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  simpa using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hle


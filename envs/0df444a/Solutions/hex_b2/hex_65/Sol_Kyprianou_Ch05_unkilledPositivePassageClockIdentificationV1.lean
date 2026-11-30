-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPositivePassageClockIdentificationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:02:00.484259+00:00
-- url     : https://prove2.me/submissions/31445ba0-dfac-47f2-930f-e6f032135d3a

import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (x : Real) (w : Omega) (T : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < Y t w}))
    (hfin : PassageFinite Y death x w) :
    T ≠ ⊤ ∧ passageFiniteTime Y death x w = T.toNNReal := by
  have hc := strictKilledClockFromUnkilledV1 Y death x w T hT
  rw [hKilled.2.2.2.1 rfl w] at hc
  have htop : T ≠ ⊤ := by
    intro h
    simp [h] at hc
    exact hfin hc
  refine ⟨htop, ?_⟩
  split at hc
  · exact congrArg ENNReal.toNNReal hc
  · exact False.elim (hfin hc)

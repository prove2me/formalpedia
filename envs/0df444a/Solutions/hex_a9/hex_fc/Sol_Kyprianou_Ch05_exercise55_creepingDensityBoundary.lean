-- Prove2me | solution 1 for Kyprianou.Ch05.exercise55_creepingDensityBoundary
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:45:37.107775+00:00
-- url     : https://prove2.me/submissions/fed27bc4-6c34-4270-9f71-64604ff8992f

import Theorems.hex_2a.hex_21.Thm_Kyprianou_Ch05_exercise55CreepingZeroInfiniteActivityV1
import Theorems.hex_82.hex_24.Thm_Kyprianou_Ch05_exercise55CreepingZeroFiniteActivityV1
import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch05_exercise55CreepingPositiveDriftV1
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set Kyprianou.Ch05 Classical

/-- Exercise 5.5, all four subparts, including equation (5.20). -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
 :
  ((d = 0 →
      ∀ alpha x : Real, 0 ≤ alpha → 0 < x →
        exponentialCreepingMoment P Y death alpha x = 0) ∧
    (0 < d →
      ∀ alpha : Real, 0 ≤ alpha →
        ∃ ualpha : Real → Real,
          ContinuousOn ualpha (Set.Ioi (0 : Real)) ∧
          (∀ x : Real, 0 < x → 0 < ualpha x) ∧
          ((U alpha).restrict (Set.Ioi (0 : Real)) =
            ((volume : Measure Real).restrict (Set.Ioi (0 : Real))).withDensity
               (fun x : Real => ENNReal.ofReal (ualpha x))) ∧
          (∀ x : Real, 0 < x →
            exponentialCreepingMoment P Y death alpha x =
              d * ualpha x) ∧
          Tendsto ualpha
            (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds (1 / d))))
 := by
  constructor
  · intro hd
    by_cases h : Pi (Ioi (0 : ℝ)) = ⊤
    · exact exercise55CreepingZeroInfiniteActivityV1 P Y Yleft death d Pi Phi U
        hKilled hTriplet hLaplaceLaw hPotential hLeft h hd
    · exact exercise55CreepingZeroFiniteActivityV1 P Y Yleft death d Pi Phi U
        hKilled hTriplet hLaplaceLaw hPotential hLeft h hd
  · exact exercise55CreepingPositiveDriftV1 P Y Yleft death d Pi Phi U
      hKilled hTriplet hLaplaceLaw hPotential hLeft

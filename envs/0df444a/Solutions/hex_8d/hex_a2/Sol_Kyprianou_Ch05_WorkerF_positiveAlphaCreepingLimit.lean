-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.positiveAlphaCreepingLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:29:20.811729+00:00
-- url     : https://prove2.me/submissions/e70a4743-c75d-4262-b8cc-3d47a3b88e8e

import Theorems.hex_47.hex_31.Thm_Kyprianou_Ch05_WorkerF_positiveAlphaCreepingZeroDrift
import Theorems.hex_5c.hex_2a.Thm_Kyprianou_Ch05_WorkerF_positiveAlphaCreepingPositiveDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05
open Set
open scoped Topology

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d alpha : Real) (Pi : Measure Real)
    (Phi : Real → Real) (U : Real → Measure Real)
    (hEta : 0 < eta)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
         Real.exp (-(t : Real) * (Phi theta-eta)))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hClassL : IsTailRatioClassL (U 0) alpha)
    (hExtMoment : IntegrableOn
      (fun z : Real => Real.exp (alpha*z)-1) (Set.Ioi 0) Pi)
    (hExtendedPhi : Phi (-alpha) = eta-d*alpha +
      ∫ z in Set.Ioi (0 : Real),
         (1-Real.exp (alpha*z)) ∂Pi)
 :
  (0 < alpha →
       Tendsto
         (fun x : Real =>
           (P {omega : Omega |
             PassageFinite Y death x omega ∧
             passageOvershoot Y death x omega = 0}).toReal /
             (P {omega : Omega |
                 PassageFinite Y death x omega}).toReal)
         atTop (nhds (d*alpha/eta)))
 := by
  intro ha
  rcases eq_or_lt_of_le hTriplet.2.1 with hd | hd
  · exact WorkerF.positiveAlphaCreepingZeroDrift P Y death eta d alpha Pi Phi U
      hEta hKilled hTriplet hLaplaceLaw hPotential hClassL hExtMoment hExtendedPhi hd.symm ha
  · exact WorkerF.positiveAlphaCreepingPositiveDrift P Y death eta d alpha Pi Phi U
      hEta hKilled hTriplet hLaplaceLaw hPotential hClassL hExtMoment hExtendedPhi hd ha

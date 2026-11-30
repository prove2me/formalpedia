-- Prove2me | solution 1 for Kyprianou.Ch05.finiteMeanCreepingProbabilityLimit
-- status  : ACCEPTED   (prove)
-- author  : @Jonats Zerep
-- created : 2026-11-26T14:33:18.490226+00:00
-- url     : https://prove2.me/submissions/5e94fff3-a26c-4bfd-8d54-acdd15121483

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Theorems.hex_af.hex_f9.Thm_Kyprianou_Ch05_creepingLimitFromPotentialLimits
import Theorems.hex_fc.hex_b2.Thm_Kyprianou_Ch05_subordinatorPotentialRenewalLimits
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- Theorem 5.7, creeping conjunct: limiting creeping probability. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ omega, Y 1 omega ∂P)
    (hNonLattice : NonLatticeMeasure (U 0)) :
  Tendsto (fun x : Real => creepingProbability P Y death x)
    atTop (nhds (d / (∫ omega, Y 1 omega ∂P))) := by
  have hPot := (Kyprianou.Ch05.subordinatorPotentialRenewalLimits
    P Y death hKilled U hPotential hFiniteMean hPositiveMean).1 hNonLattice
  exact Kyprianou.Ch05.creepingLimitFromPotentialLimits
    P Y Yleft death d Pi Phi hKilled hTriplet hLaplaceLaw hLeft U hPotential
    hFiniteMean hPositiveMean hNonLattice hPot

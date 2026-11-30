-- Prove2me | solution 1 for Kyprianou.Ch05.killedPotential_nonLattice_of_finiteActivity
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-26T03:21:36.166928+00:00
-- url     : https://prove2.me/submissions/ac113353-c135-4661-873c-328a13b9290d

import Mathlib
import Mathlib.MeasureTheory.Group.Convolution
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Theorems.hex_71.hex_7c.Thm_Kyprianou_Ch05_killedPotential_firstJump_offLattice_charge
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : Kyprianou.Ch05.IsKilledSubordinator P Y death eta)
    (hTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (U : Real → Measure Real)
    (hPotential : Kyprianou.Ch05.IsKilledPotentialFamily P Y death U) :
  (Pi (Set.Ioi (0 : Real)) < ⊤ →
     Kyprianou.Ch05.NonLatticeMeasure Pi →
     ∀ q : Real, 0 ≤ q → Kyprianou.Ch05.NonLatticeMeasure (U q)) := by
  intro hFin hNL q hq h hh
  exact Kyprianou.Ch05.killedPotential_firstJump_offLattice_charge
    P Y death eta d Pi Phi hKilled hTriplet hLaplaceLaw U hPotential
    hFin h hh (hNL h hh) q hq

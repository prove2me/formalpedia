-- Prove2me | solution 2 for Kyprianou.Ch05.regularVariationPotentialLimitAtZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-26T21:46:44.12554+00:00
-- url     : https://prove2.me/submissions/aeaa40e4-0cdc-49a2-a4e5-93a9a48c67b3

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Theorems.hex_f7.hex_69.Thm_Kyprianou_Ch05_potentialSupportNonnegative
import Theorems.hex_20.hex_69.Thm_Kyprianou_Ch05_potentialAllScalesFromLaplaceRatios
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05 Set

/-- Corrected potential limit via the reciprocal slow factor and Karamata. -/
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
    (alpha : Real) (hAlpha : 0 ≤ alpha ∧ alpha ≤ 1)
    (hRV : RegularlyVaryingAtZero Phi alpha) :
  (∀ lambda : Real, 0 < lambda →
        Tendsto
          (fun x : Real =>
            ((U 0) (Set.Icc (0 : Real) (lambda * x))).toReal *
              Phi (1 / x))
          atTop
          (nhds (lambda ^ alpha / Real.Gamma (1+alpha)))) := by
  have hsup := potentialSupportNonnegative P Y death U hKilled hPotential
  have hLap (t : Real) (ht : 0 < t) :
      positiveLaplace (U 0) t = (ENNReal.ofReal (Phi t))⁻¹ := by
    simpa [positiveLaplace] using
      killedPotential_laplaceTransform P Y death 0 d Pi Phi hKilled hTriplet
        (by simpa using hLaplaceLaw) U hPotential 0 le_rfl t ht.le
  intro a ha
  exact potentialAllScalesFromLaplaceRatios (U 0) Phi alpha atTop
    (nhdsWithin (0 : Real) (Set.Ioi 0)) hAlpha.1 hsup hRV.1 hLap
    (eventually_gt_atTop 0) tendsto_inv_atTop_nhdsGT_zero hRV.2 a ha
    (tendsto_id.const_mul_atTop ha)

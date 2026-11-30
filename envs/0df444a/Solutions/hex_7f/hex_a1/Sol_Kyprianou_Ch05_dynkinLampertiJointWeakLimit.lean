-- Prove2me | solution 1 for Kyprianou.Ch05.dynkinLampertiJointWeakLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:42:45.42578+00:00
-- url     : https://prove2.me/submissions/1fa6ccf0-ab27-44b6-9ac1-5cd975aca6ca

import Theorems.hex_b5.hex_53.Thm_Kyprianou_Ch05_regularVariationPotentialAndTailLimits
import Theorems.hex_a9.hex_bc.Thm_Kyprianou_Ch05_dynkinLampertiWeakLimitFromPotentialTailsV1
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05 Set
open scoped Topology
/-- Apply the two endpoint versions of Lemma 5.17 to the common probability convergence bridge. -/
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
    (alpha : Real) (hAlpha : 0 < alpha ∧ alpha < 1)
    (hRV : RegularlyVaryingAtZero Phi alpha ∨
            RegularlyVaryingAtInfinity Phi alpha) :
  ((RegularlyVaryingAtZero Phi alpha →
     ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
       Tendsto
         (fun x : Real => scaledPassageTestExpectation P Y Yleft death x f)
         atTop (nhds (dynkinLampertiTestIntegral alpha f))) ∧
   (RegularlyVaryingAtInfinity Phi alpha →
     ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
       Tendsto
         (fun x : Real => scaledPassageTestExpectation P Y Yleft death x f)
         (nhdsWithin (0 : Real) (Set.Ioi 0))
         (nhds (dynkinLampertiTestIntegral alpha f))))
 := by
  have h := regularVariationPotentialAndTailLimits P Y Yleft death d Pi Phi hKilled
    hTriplet hLaplaceLaw hLeft U hPotential alpha ⟨hAlpha.1.le,hAlpha.2.le⟩ hRV
  constructor
  · intro hzero
    exact dynkinLampertiWeakLimitFromPotentialTailsV1 P Y Yleft death d Pi Phi U
      hKilled hTriplet hLaplaceLaw hLeft hPotential atTop alpha hAlpha.1 hAlpha.2
      (eventually_gt_atTop 0) hzero.1 (h.1 hzero).1 ((h.1 hzero).2 hAlpha.2)
  · intro hinfty
    exact dynkinLampertiWeakLimitFromPotentialTailsV1 P Y Yleft death d Pi Phi U
      hKilled hTriplet hLaplaceLaw hLeft hPotential (nhdsWithin (0 : Real) (Set.Ioi 0))
      alpha hAlpha.1 hAlpha.2 self_mem_nhdsWithin hinfty.1
      (h.2 hinfty).1 ((h.2 hinfty).2 hAlpha.2)

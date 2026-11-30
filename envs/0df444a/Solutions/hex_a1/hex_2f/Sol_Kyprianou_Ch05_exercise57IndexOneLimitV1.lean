-- Prove2me | solution 1 for Kyprianou.Ch05.exercise57IndexOneLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:49:04.277116+00:00
-- url     : https://prove2.me/submissions/3d814ce3-8873-420d-a556-867fc90c5e6b

import Theorems.hex_b5.hex_53.Thm_Kyprianou_Ch05_regularVariationPotentialAndTailLimits
import Theorems.hex_28.hex_61.Thm_Kyprianou_Ch05_indexOnePassageLimitFromRatiosV1
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

open Set
open scoped Topology
/-- Index-one regular variation forces the normalised prelevel and overshoot to concentrate. -/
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
    (hLeft : IsLeftLimitVersion P Y Yleft) :
(∀ atZero : Bool,
      (if atZero then RegularlyVaryingAtZero Phi 1
       else RegularlyVaryingAtInfinity Phi 1) →
      ∀ epsilon : Real, 0 < epsilon →
        Tendsto
          (fun x : Real =>
            (P {omega : Omega |
              PassageFinite Y death x omega ∧
              (|Yleft (passageFiniteTime Y death x omega) omega / x - 1| >
                 epsilon ∨
               passageOvershoot Y death x omega / x > epsilon)}).toReal)
          (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
          (nhds 0)) := by
  intro atZero hRV
  have hor : RegularlyVaryingAtZero Phi 1 ∨ RegularlyVaryingAtInfinity Phi 1 := by
    cases atZero
    · exact Or.inr hRV
    · exact Or.inl hRV
  have h16 := regularVariationPotentialAndTailLimits P Y Yleft death d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft U hPotential 1 ⟨zero_le_one,le_rfl⟩ hor
  cases atZero
  · have hratio := (hRV.2 2 (by norm_num : (0 : Real) < 2)).comp
      (tendsto_inv_nhdsGT_zero (𝕜 := Real))
    simp only [Real.rpow_one,one_div,Function.comp_apply] at hratio
    exact indexOnePassageLimitFromRatiosV1 P Y Yleft death d Pi Phi U hKilled hTriplet
      hLaplaceLaw hLeft hPotential _ self_mem_nhdsWithin hRV.1
      (by simpa [Function.comp_def,one_div] using hratio) (h16.2 hRV).1
  · have hratio := (hRV.2 2 (by norm_num : (0 : Real) < 2)).comp
      (tendsto_inv_atTop_nhdsGT_zero (𝕜 := Real))
    simp only [Real.rpow_one,one_div,Function.comp_apply] at hratio
    exact indexOnePassageLimitFromRatiosV1 P Y Yleft death d Pi Phi U hKilled hTriplet
      hLaplaceLaw hLeft hPotential _ (eventually_gt_atTop 0) hRV.1
      (by simpa [Function.comp_def,one_div] using hratio) (h16.1 hRV).1

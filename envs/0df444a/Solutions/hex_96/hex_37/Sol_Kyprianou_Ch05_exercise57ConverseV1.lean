-- Prove2me | solution 1 for Kyprianou.Ch05.exercise57ConverseV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:22:34.53963+00:00
-- url     : https://prove2.me/submissions/dbed9c18-2d73-4fa0-af20-1cc36033e196

import Theorems.hex_38.hex_b8.Thm_Kyprianou_Ch05_weakPassageProbabilityLimitForcesPositiveExponentV1
import Theorems.hex_1b.hex_aa.Thm_Kyprianou_Ch05_unkilledLaplaceExponentScalingBoundsV1
import Theorems.hex_dc.hex_e1.Thm_Kyprianou_Ch05_unkilledExponentPositiveAllFromPathV1
import Theorems.hex_79.hex_b2.Thm_Kyprianou_Ch05_passageWeakLimitImpliesPositiveRatioLimitsV1
import Theorems.hex_35.hex_f0.Thm_Kyprianou_Ch05_positiveScaleRatioLimitsPowerV1
import Theorems.hex_55.hex_ea.Thm_Kyprianou_Ch05_passageWeakLimitEndpointRestrictionsV1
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
open scoped Topology Classical
/-- The weak limit gives a regular-variation power; the endpoint laws exclude degenerate indices. -/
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
     ∀ mu : Measure (Real × Real), IsProbabilityMeasure mu →
       (∀ f : Real × Real → Real, IsBoundedContinuousTest f →
         Tendsto
           (fun x : Real =>
             ∫ omega in {omega : Omega | PassageFinite Y death x omega},
               f (Yleft (passageFiniteTime Y death x omega) omega / x,
                  passageOvershoot Y death x omega / x) ∂P)
           (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
           (nhds (∫ z : Real × Real, f z ∂mu))) →
       (∃ alpha : Real,
          0 ≤ alpha ∧ alpha ≤ 1 ∧
          (if atZero then RegularlyVaryingAtZero Phi alpha
           else RegularlyVaryingAtInfinity Phi alpha)) ∧
       ((¬∃ z : Real × Real, mu = Measure.dirac z) →
         ∃ alpha : Real,
           0 < alpha ∧ alpha < 1 ∧
           (if atZero then RegularlyVaryingAtZero Phi alpha
            else RegularlyVaryingAtInfinity Phi alpha))) := by
  intro atZero mu hmu hW
  letI : IsProbabilityMeasure mu := hmu
  let l : Filter Real := if atZero then atTop else nhdsWithin 0 (Ioi 0)
  let k : Filter Real := if atZero then nhdsWithin 0 (Ioi 0) else atTop
  haveI : NeBot l := by cases atZero <;> dsimp [l] <;> infer_instance
  haveI : NeBot k := by cases atZero <;> dsimp [k] <;> infer_instance
  haveI : l.IsCountablyGenerated := by cases atZero <;> dsimp [l] <;> infer_instance
  have hp : ∀ᶠ x in l, 0 < x := by
    cases atZero
    · exact self_mem_nhdsWithin
    · exact eventually_gt_atTop 0
  have hk : ∀ᶠ x in k, 0 < x := by
    cases atZero
    · exact eventually_gt_atTop 0
    · exact self_mem_nhdsWithin
  have hscale (a : Real) (ha : 0 < a) : Tendsto (fun x => a*x) l l := by
    cases atZero
    · simpa [l] using
        (Filter.TendstoNhdsWithinIoi.const_mul ha
          (tendsto_id : Tendsto id (nhdsWithin (0 : Real) (Ioi 0)) (nhdsWithin 0 (Ioi 0))))
    · exact (tendsto_const_mul_atTop_of_pos ha).2 tendsto_id
  have hkscale (a : Real) (ha : 0 < a) : Tendsto (fun x => a*x) k k := by
    cases atZero
    · exact (tendsto_const_mul_atTop_of_pos ha).2 tendsto_id
    · simpa [k] using
        (Filter.TendstoNhdsWithinIoi.const_mul ha
          (tendsto_id : Tendsto id (nhdsWithin (0 : Real) (Ioi 0)) (nhdsWithin 0 (Ioi 0))))
  have hinv : Tendsto (fun x : Real => x⁻¹) k l := by
    cases atZero
    · exact tendsto_inv_atTop_nhdsGT_zero
    · exact tendsto_inv_nhdsGT_zero
  have h1 := weakPassageProbabilityLimitForcesPositiveExponentV1 P Y Yleft death d Pi Phi
    hKilled hTriplet hLaplaceLaw l hp mu hW
  have hpos := unkilledExponentPositiveAllFromPathV1 P Y death Phi hKilled
    hLaplaceLaw d Pi hTriplet h1
  obtain ⟨hm,hb⟩ := unkilledLaplaceExponentScalingBoundsV1 d Pi Phi hTriplet
  have hr := passageWeakLimitImpliesPositiveRatioLimitsV1 P Y Yleft death d Pi Phi U
    hKilled hTriplet hLaplaceLaw hLeft hPotential h1 l k hp
    (fun a ha => by simpa only [mul_comm] using hscale a ha) mu hW hinv
  obtain ⟨alpha,hAlpha,hlim⟩ := positiveScaleRatioLimitsPowerV1 Phi k hk hpos hkscale hm hb hr
  have hRV : if atZero then RegularlyVaryingAtZero Phi alpha else RegularlyVaryingAtInfinity Phi alpha := by
    cases atZero
    · exact ⟨hpos,hlim⟩
    · exact ⟨hpos,hlim⟩
  refine ⟨⟨alpha,hAlpha.1,hAlpha.2,hRV⟩,?_⟩
  intro hnd
  obtain ⟨h0,h1'⟩ := passageWeakLimitEndpointRestrictionsV1 P Y Yleft death d Pi Phi U
    hKilled hTriplet hLaplaceLaw hPotential hLeft atZero mu hW
  have hpA : 0 < alpha := lt_of_le_of_ne hAlpha.1 (by
    intro he
    exact h0 (he.symm ▸ hRV))
  have hA1 : alpha < 1 := lt_of_le_of_ne hAlpha.2 (by
    intro he
    exact hnd ⟨(1,0),h1' (he ▸ hRV)⟩)
  exact ⟨alpha,hpA,hA1,hRV⟩

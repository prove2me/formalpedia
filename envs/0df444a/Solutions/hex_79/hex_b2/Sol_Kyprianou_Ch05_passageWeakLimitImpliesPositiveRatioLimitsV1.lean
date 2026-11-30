-- Prove2me | solution 1 for Kyprianou.Ch05.passageWeakLimitImpliesPositiveRatioLimitsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:03:17.750938+00:00
-- url     : https://prove2.me/submissions/8f85e08f-bca5-4705-ad4d-ba240fda5e4a

import Theorems.hex_5e.hex_c4.Thm_Kyprianou_Ch05_passageWeakLimitImpliesIntegratedMomentLimitV1
import Theorems.hex_dc.hex_e1.Thm_Kyprianou_Ch05_unkilledExponentPositiveAllFromPathV1
import Theorems.hex_1b.hex_aa.Thm_Kyprianou_Ch05_unkilledLaplaceExponentScalingBoundsV1
import Theorems.hex_d9.hex_f6.Thm_Kyprianou_Ch05_exercise57ScaledFullTransformV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The positive reciprocal ratios follow from the scaled spatial transform. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (h1 : 0 < Phi 1) (l k : Filter Real) [l.IsCountablyGenerated] [NeBot l]
    (hp : ∀ᶠ t in l, 0 < t)
    (hscale : ∀ y : Real, 0 < y → Tendsto (fun t => t*y) l l)
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (hW : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => ∫ w in {w : Omega | PassageFinite Y death x w},
        f (Yleft (passageFiniteTime Y death x w) w / x,
          passageOvershoot Y death x w / x) ∂P) l (nhds (∫ z, f z ∂mu)))
    (hinv : Tendsto (fun s : Real => s⁻¹) k l) :
    ∀ a : Real, 1 ≤ a → ∃ r : Real, 0 < r ∧
      Tendsto (fun s => Phi (a*s)/Phi s) k (nhds r) := by
  have hpos := unkilledExponentPositiveAllFromPathV1 P Y death Phi hKilled
    hLaplaceLaw d Pi hTriplet h1
  have hb := (unkilledLaplaceExponentScalingBoundsV1 d Pi Phi hTriplet).2
  have hzero : Phi 0 = 0 := by rw [hTriplet.2.2.2.2 0 le_rfl]; simp
  intro a ha
  let R := ∫ y in Ioi (0 : Real), Real.exp (-y) *
    (∫ z : Real × Real, Real.exp (-(a-1)*y*min 1 (max 0 z.1)) ∂mu)
  have h := passageWeakLimitImpliesIntegratedMomentLimitV1 P Y Yleft death d Pi Phi U
    hKilled hTriplet hLaplaceLaw hLeft hPotential h1 l hp hscale mu hW (a-1) (sub_nonneg.mpr ha)
  have hr : Tendsto (fun t => Phi (1/t)/Phi (a/t)) l (nhds R) := by
    apply h.congr'
    filter_upwards [hp] with t ht
    have he := exercise57ScaledFullTransformV1 P Y Yleft death d Pi Phi U hKilled hTriplet
      hLaplaceLaw hPotential hLeft (a-1) 0 1 t (sub_nonneg.mpr ha) le_rfl zero_lt_one ht
    simpa only [neg_mul,one_mul,zero_div,hzero,sub_zero,show 1+(a-1)=a by ring] using he
  have hR : 1/a ≤ R := by
    apply ge_of_tendsto hr
    filter_upwards [hp] with t ht
    have hat : 0 < a/t := div_pos (zero_lt_one.trans_le ha) ht
    apply (le_div_iff₀ (hpos _ hat)).2
    have hh := hb a (1/t) ha (one_div_pos.mpr ht)
    rw [mul_one_div] at hh
    have hmul := mul_le_mul_of_nonneg_left hh (one_div_pos.mpr (zero_lt_one.trans_le ha)).le
    simpa only [← mul_assoc,one_div_mul_cancel (ne_of_gt (zero_lt_one.trans_le ha)),one_mul] using hmul
  have hRp : 0 < R := (one_div_pos.mpr (zero_lt_one.trans_le ha)).trans_le hR
  refine ⟨R⁻¹,inv_pos.mpr hRp,?_⟩
  have hh := (hr.inv₀ hRp.ne').comp hinv
  apply hh.congr'
  have hs : ∀ᶠ s in k, 0 < s := by
    have hh := hinv.eventually hp
    filter_upwards [hh] with s hs
    exact inv_pos.mp hs
  filter_upwards [hs] with s hs
  simp [Function.comp_def,one_div,inv_div,inv_inv]

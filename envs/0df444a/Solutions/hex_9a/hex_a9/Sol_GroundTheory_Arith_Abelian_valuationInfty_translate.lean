-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.valuationInfty_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:02:51.24152+00:00
-- url     : https://prove2.me/submissions/4e49b1ee-0141-4b4d-956c-00e0d2184f6a

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_5c.hex_b5.Thm_GroundTheory_Arith_Abelian_translate_zero
import Theorems.hex_d9.hex_55.Thm_GroundTheory_Arith_Abelian_translate_translate_neg
import Theorems.hex_53.hex_de.Thm_GroundTheory_Arith_Abelian_valuationInfty_const_le
import Theorems.hex_36.hex_50.Thm_GroundTheory_Arith_Abelian_valuationInfty_translate_genX_sub_lt
import Theorems.hex_7f.hex_6b.Thm_GroundTheory_Arith_Abelian_valuationInfty_translate_genY_sub_lt
import Theorems.hex_ca.hex_90.Thm_GroundTheory_Arith_Abelian_algebraMap_XClass
import Theorems.hex_1d.hex_1e.Thm_GroundTheory_Arith_Abelian_algebraMap_YClass
import Theorems.hex_5b.hex_c6.Thm_GroundTheory_Arith_Abelian_exists_eq_pow_valuation_of_le_one
import Theorems.hex_fb.hex_5f.Thm_GroundTheory_Arith_Abelian_exists_valuationPoint_eq_exp_neg_one
import Theorems.hex_6d.hex_c2.Thm_GroundTheory_Arith_Abelian_ordInfty_algebraMap_const
import Theorems.hex_6e.hex_f3.Thm_GroundTheory_Arith_Abelian_valuationInfty_eq_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
variable [W.IsElliptic]
variable [IsAlgClosed F]
local notation "ι" => algebraMap F (WeierstrassCurve.Affine.FunctionField
  (WeierstrassCurve.toAffine W))
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (R : W.toAffine.Point) (f : W.toAffine.FunctionField) :
    valuationInfty W (translate W R f) = valuationPoint W R f := by
  cases R with
  | zero =>
    rw [show (Point.zero : W.toAffine.Point) = 0 from rfl, translate_zero]
    rfl
  | some xR yR hR =>
    let w := (valuationInfty W).comap (translate W (.some xR yR hR)).toRingHom
    have hwapp : ∀ g, w g = valuationInfty W (translate W (.some xR yR hR) g) := fun g => rfl
    have hF : ∀ c : F, c ≠ 0 → w (ι c) = 1 := fun c hc => by
      rw [hwapp, AlgHom.commutes,
        valuationInfty_eq_exp W ((map_ne_zero_iff _ (algebraMap F _).injective).mpr hc),
        ordInfty_algebraMap_const W hc, neg_zero, exp_zero]
    have hx : w (genX W) ≤ 1 := by
      rw [hwapp, ← sub_add_cancel (translate W (.some xR yR hR) (genX W)) (ι xR)]
      exact Valuation.map_add_le _ (valuationInfty_translate_genX_sub_lt W hR).le
        (valuationInfty_const_le W xR)
    obtain ⟨t, ht⟩ := exists_valuationPoint_eq_exp_neg_one W 0
    change valuationInfty W t = exp (-1) at ht
    have hinv := translate_translate_neg W (.some xR yR hR) t
    have ht0 : translate W (-(.some xR yR hR)) t ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hinv
      rw [← hinv, map_zero] at ht
      exact exp_ne_zero ht.symm
    have hwt : w (translate W (-(.some xR yR hR)) t) = exp (-1) := by rw [hwapp, hinv, ht]
    have hnt : ∃ g, g ≠ 0 ∧ w g ≠ 1 := ⟨_, ht0, by
      rw [hwt, Ne, ← exp_zero, exp_inj]; norm_num⟩
    obtain ⟨v, hv, e, he, hwe⟩ := exists_eq_pow_valuation_of_le_one w hF hx hnt
    have hvR : v = heightOneOfNonsingular hR := by
      have hle : XYIdeal W.toAffine xR (C yR) ≤ v.asIdeal := by
        rw [XYIdeal, Ideal.span_le]
        rintro _ (rfl | rfl)
        · rw [SetLike.mem_coe, hv, algebraMap_XClass, hwapp, map_sub, AlgHom.commutes]
          exact valuationInfty_translate_genX_sub_lt W hR
        · rw [SetLike.mem_coe, hv, algebraMap_YClass, hwapp, map_sub, AlgHom.commutes]
          exact valuationInfty_translate_genY_sub_lt W hR
      exact HeightOneSpectrum.ext ((isMaximal_XYIdeal hR.1).eq_of_le v.isPrime.ne_top hle).symm
    subst hvR
    have he1 : e = 1 := by
      have h1 := hwe (translate W (-(.some xR yR hR)) t)
      rw [hwt] at h1
      have hγ : (heightOneOfNonsingular hR).valuation W.toAffine.FunctionField
          (translate W (-(.some xR yR hR)) t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht0
      obtain ⟨g, hg⟩ : ∃ g : ℤ, (heightOneOfNonsingular hR).valuation W.toAffine.FunctionField
          (translate W (-(.some xR yR hR)) t) = exp g := ⟨_, (exp_log hγ).symm⟩
      rw [hg, ← exp_nsmul, exp_inj, nsmul_eq_mul] at h1
      have hdvd : (e : ℤ) ∣ 1 := ⟨-g, by linarith⟩
      have := Int.eq_one_of_dvd_one (by positivity) hdvd
      exact_mod_cast this
    subst he1
    rw [← hwapp, hwe, pow_one]
    rfl
end GroundTheory.Arith.Abelian

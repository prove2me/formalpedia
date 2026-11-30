-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.valuationInfty_translate_genY_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:12:59.478777+00:00
-- url     : https://prove2.me/submissions/28186f6f-c0f6-4d09-b4d8-b7598ee56dfd

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_05.hex_99.Thm_GroundTheory_Arith_Abelian_valuationInfty_genX
import Theorems.hex_04.hex_9f.Thm_GroundTheory_Arith_Abelian_valuationInfty_genY
import Theorems.hex_53.hex_de.Thm_GroundTheory_Arith_Abelian_valuationInfty_const_le
import Theorems.hex_e3.hex_7f.Thm_GroundTheory_Arith_Abelian_valuationInfty_const_mul_le
import Theorems.hex_68.hex_ae.Thm_GroundTheory_Arith_Abelian_valuationInfty_genX_sub_const
import Theorems.hex_49.hex_91.Thm_GroundTheory_Arith_Abelian_genX_sub_const_ne_zero
import Theorems.hex_6f.hex_52.Thm_GroundTheory_Arith_Abelian_translate_coords
import Theorems.hex_3d.hex_f8.Thm_GroundTheory_Arith_Abelian_genY_sq_add
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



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
theorem _root_.solution {xR yR : F} (hR : W.toAffine.Nonsingular xR yR) :
    valuationInfty W (translate W (.some xR yR hR) (genY W) - ι yR) < 1 := by
  obtain ⟨hu, hvv⟩ := translate_coords W hR
  set u := translate W (.some xR yR hR) (genX W)
  set vv := translate W (.some xR yR hR) (genY W)
  set D := genX W - ι xR with hDdef
  have hD : D ≠ 0 := genX_sub_const_ne_zero W xR
  set ℓ := (genY W - ι yR) / D
  have hℓ : ℓ * D = genY W - ι yR := div_mul_cancel₀ _ hD
  have hid : D ^ 2 * (u - ι xR) = ι (-(W.a₁ * xR + W.a₃ + 2 * yR)) * genY W +
      ι (3 * xR ^ 2 + 2 * W.a₂ * xR + W.a₄ - W.a₁ * yR) * genX W +
      ι (W.a₁ * xR * yR - W.a₂ * xR ^ 2 + W.a₆ - 2 * xR ^ 3 + yR ^ 2) := by
    rw [hu]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    linear_combination (ℓ * D + (genY W - ι yR)) * hℓ + ι W.a₁ * D * hℓ + genY_sq_add W
  have hid2 : D ^ 3 * (vv - ι yR) =
      (ι (W.a₁ * yR - 2 * W.a₂ * xR - W.a₄ - 3 * xR ^ 2) * genX W +
        ι (-W.a₁ ^ 2 * xR ^ 2 - 2 * W.a₁ * W.a₃ * xR - 4 * W.a₁ * xR * yR + W.a₂ * xR ^ 2 -
          W.a₃ ^ 2 - 3 * W.a₃ * yR - W.a₆ + 2 * xR ^ 3 - 3 * yR ^ 2)) * genY W +
      ι (W.a₁ ^ 2 * yR - W.a₁ * W.a₂ * xR - W.a₁ * W.a₄ + W.a₂ * W.a₃ + 2 * W.a₂ * yR +
        3 * W.a₃ * xR + 6 * xR * yR) * genX W ^ 2 +
      ι (-2 * W.a₁ ^ 2 * xR * yR + 3 * W.a₁ * W.a₂ * xR ^ 2 + 2 * W.a₁ * W.a₄ * xR -
        W.a₁ * W.a₆ + 2 * W.a₁ * xR ^ 3 - 2 * W.a₁ * yR ^ 2 + 2 * W.a₂ * xR * yR + W.a₃ * W.a₄ -
        3 * W.a₃ * xR ^ 2 + 3 * W.a₄ * yR - 3 * xR ^ 2 * yR) * genX W +
      ι (W.a₁ ^ 2 * xR ^ 2 * yR - W.a₁ * W.a₂ * xR ^ 3 + 2 * W.a₁ * W.a₆ * xR - W.a₁ * xR ^ 4 +
        2 * W.a₁ * xR * yR ^ 2 - W.a₂ * xR ^ 2 * yR + W.a₃ * W.a₆ + W.a₃ * xR ^ 3 +
        3 * W.a₆ * yR + yR ^ 3) := by
    rw [hvv]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] at hid ⊢
    linear_combination (-(D ^ 2 * u) + D ^ 2 * genX W) * hℓ +
      (-(genY W - ι yR) - ι W.a₁ * D) * hid +
      (ι W.a₁ * ι xR + ι W.a₃ + 2 * ι yR) * genY_sq_add W
  have hx2 : valuationInfty W (genX W) ≤ exp 5 := by
    rw [valuationInfty_genX, exp_le_exp]; norm_num
  have hM : valuationInfty W ((ι (W.a₁ * yR - 2 * W.a₂ * xR - W.a₄ - 3 * xR ^ 2) * genX W +
        ι (-W.a₁ ^ 2 * xR ^ 2 - 2 * W.a₁ * W.a₃ * xR - 4 * W.a₁ * xR * yR + W.a₂ * xR ^ 2 -
          W.a₃ ^ 2 - 3 * W.a₃ * yR - W.a₆ + 2 * xR ^ 3 - 3 * yR ^ 2)) * genY W +
      ι (W.a₁ ^ 2 * yR - W.a₁ * W.a₂ * xR - W.a₁ * W.a₄ + W.a₂ * W.a₃ + 2 * W.a₂ * yR +
        3 * W.a₃ * xR + 6 * xR * yR) * genX W ^ 2 +
      ι (-2 * W.a₁ ^ 2 * xR * yR + 3 * W.a₁ * W.a₂ * xR ^ 2 + 2 * W.a₁ * W.a₄ * xR -
        W.a₁ * W.a₆ + 2 * W.a₁ * xR ^ 3 - 2 * W.a₁ * yR ^ 2 + 2 * W.a₂ * xR * yR + W.a₃ * W.a₄ -
        3 * W.a₃ * xR ^ 2 + 3 * W.a₄ * yR - 3 * xR ^ 2 * yR) * genX W +
      ι (W.a₁ ^ 2 * xR ^ 2 * yR - W.a₁ * W.a₂ * xR ^ 3 + 2 * W.a₁ * W.a₆ * xR - W.a₁ * xR ^ 4 +
        2 * W.a₁ * xR * yR ^ 2 - W.a₂ * xR ^ 2 * yR + W.a₃ * W.a₆ + W.a₃ * xR ^ 3 +
        3 * W.a₆ * yR + yR ^ 3)) ≤ exp 5 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
    · rw [Valuation.map_mul, valuationInfty_genY]
      have h1 : valuationInfty W (ι (W.a₁ * yR - 2 * W.a₂ * xR - W.a₄ - 3 * xR ^ 2) * genX W +
          ι (-W.a₁ ^ 2 * xR ^ 2 - 2 * W.a₁ * W.a₃ * xR - 4 * W.a₁ * xR * yR + W.a₂ * xR ^ 2 -
            W.a₃ ^ 2 - 3 * W.a₃ * yR - W.a₆ + 2 * xR ^ 3 - 3 * yR ^ 2)) ≤ exp 2 :=
        Valuation.map_add_le _ (valuationInfty_const_mul_le W _ (valuationInfty_genX W).le)
          ((valuationInfty_const_le W _).trans (by rw [← exp_zero, exp_le_exp]; norm_num))
      calc _ ≤ exp 2 * exp 3 := mul_le_mul_left h1 _
        _ = exp 5 := by rw [← exp_add]; norm_num
    · refine valuationInfty_const_mul_le W _ ?_
      rw [Valuation.map_pow, valuationInfty_genX, ← exp_nsmul, exp_le_exp]; norm_num
    · exact valuationInfty_const_mul_le W _ hx2
    · exact (valuationInfty_const_le W _).trans (by rw [← exp_zero, exp_le_exp]; norm_num)
  have hv := congrArg (valuationInfty W) hid2
  rw [Valuation.map_mul, Valuation.map_pow, valuationInfty_genX_sub_const] at hv
  rw [← hv] at hM
  by_contra hge
  rw [not_lt] at hge
  have : exp 2 ^ 3 ≤ exp 2 ^ 3 * valuationInfty W (vv - ι yR) := le_mul_of_one_le_right' hge
  have h6 : (exp 2 : ℤᵐ⁰) ^ 3 = exp 6 := by rw [← exp_nsmul]; norm_num
  rw [h6] at this
  have := this.trans hM
  rw [exp_le_exp] at this
  norm_num at this
end GroundTheory.Arith.Abelian

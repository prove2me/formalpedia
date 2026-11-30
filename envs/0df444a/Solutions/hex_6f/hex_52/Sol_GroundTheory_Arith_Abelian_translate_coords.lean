-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.translate_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:57:02.255493+00:00
-- url     : https://prove2.me/submissions/80114c26-b2c0-4c91-acea-81622f2a9811

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_49.hex_91.Thm_GroundTheory_Arith_Abelian_genX_sub_const_ne_zero
import Theorems.hex_2c.hex_85.Thm_GroundTheory_Arith_Abelian_liftPoint_genX
import Theorems.hex_34.hex_2c.Thm_GroundTheory_Arith_Abelian_liftPoint_genY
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
    translate W (.some xR yR hR) (genX W) =
        ((genY W - ι yR) / (genX W - ι xR)) ^ 2 + ι W.a₁ * ((genY W - ι yR) / (genX W - ι xR)) -
          ι W.a₂ - genX W - ι xR ∧
      translate W (.some xR yR hR) (genY W) =
        -((genY W - ι yR) / (genX W - ι xR) * (translate W (.some xR yR hR) (genX W) - genX W) +
          genY W) - ι W.a₁ * translate W (.some xR yR hR) (genX W) - ι W.a₃ := by
  have hne : genX W ≠ ι xR := fun h => genX_sub_const_ne_zero W xR (sub_eq_zero.mpr h)
  obtain ⟨hR', eR⟩ := constPoint_some W hR
  have hx : translate W (.some xR yR hR) (genX W) =
      xOf _ (genericPoint W + constPoint W (.some xR yR hR)) := liftPoint_genX _ _ _
  have hy : translate W (.some xR yR hR) (genY W) =
      yOf _ (genericPoint W + constPoint W (.some xR yR hR)) := liftPoint_genY _ _ _
  rw [eR, genericPoint, Point.add_of_X_ne hne] at hx hy
  simp only [xOf, yOf] at hx hy
  rw [slope_of_X_ne hne] at hx hy
  refine ⟨?_, ?_⟩
  · rw [hx]
    simp [addX, WeierstrassCurve.baseChange]
  · rw [hy, hx]
    simp [addY, negY, negAddY, addX, WeierstrassCurve.baseChange]
end GroundTheory.Arith.Abelian

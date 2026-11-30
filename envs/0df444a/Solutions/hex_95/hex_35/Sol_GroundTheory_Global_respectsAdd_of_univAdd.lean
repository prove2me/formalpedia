-- Prove2me | solution 1 for GroundTheory.Global.respectsAdd_of_univAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:09:47.699709+00:00
-- url     : https://prove2.me/submissions/76801d39-6e93-42ae-8e84-2d80222a1c94

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_2f.hex_b6.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Theorems.hex_42.hex_26.Thm_GroundTheory_Global_TransOver_neg
import Theorems.hex_74.hex_29.Thm_GroundTheory_Global_map_genEval_map
import Theorems.hex_9a.hex_21.Thm_GroundTheory_Global_halfUniversal
import Theorems.hex_86.hex_13.Thm_GroundTheory_Arith_Abelian_pointCongr_some
import Theorems.hex_f0.hex_2c.Thm_GroundTheory_Arith_Abelian_transcendental_genX
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian IntermediateField
universe u
variable {F : Type u} [Field F]
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
  (Q : (E'.baseChange E.toAffine.FunctionField).toAffine.Point)
namespace GroundTheory.Global
theorem _root_.solution (hQ : UnivAdd Q) : RespectsAdd E E' Q := by
  rw [respectsAdd_iff]
  intro L _ _ _ P₁ P₂ h₁ h₂ h₃
  set M := (E.baseChange L).toAffine.FunctionField
  set ι := IsScalarTower.toAlgHom F L M
  set T : (E.baseChange M).toAffine.Point :=
    pointCongr (baseChange_baseChange E L M) (genericPoint (E.baseChange L))
  have hT : TransOver E L T := by
    simp only [T, GroundTheory.Arith.Abelian.genericPoint, pointCongr_some]
    exact transcendental_genX _
  have hnT := hT.neg
  have hU := hnT.add_left P₂
  have e₁ := halfUniversal Q hQ P₁ h₁ _ hU
  have e₂ := halfUniversal Q hQ P₂ h₂ _ hnT
  have e₃ := halfUniversal Q hQ (P₁ + P₂) h₃ _ hnT
  have hsum : Point.map ι P₁ + (Point.map ι P₂ + -T) = Point.map ι (P₁ + P₂) + -T := by
    rw [map_add, add_assoc]
  rw [genEval_congr E hsum _ (hnT.add_left (P₁ + P₂)).isGenPt, e₃, e₂] at e₁
  have key : Point.map (genEval E _ (isGenPt_map E ι h₃)) Q =
      Point.map (genEval E _ (isGenPt_map E ι h₁)) Q +
        Point.map (genEval E _ (isGenPt_map E ι h₂)) Q := by
    have := congrArg (· - Point.map (genEval E (-T) hnT.isGenPt) Q) e₁
    simp only [add_sub_cancel_right] at this
    rw [this]
    abel
  rw [map_genEval_map Q ι h₃, map_genEval_map Q ι h₁, map_genEval_map Q ι h₂, ← map_add] at key
  exact Point.map_injective ι key
end GroundTheory.Global

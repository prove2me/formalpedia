-- Prove2me | solution 2 for SoberonConvexBody.Cells.centered_signCharacter_pos_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:33.606167+00:00
-- url     : https://prove2.me/submissions/30c3f31c-a8c3-40be-bcbc-1d41466be4cd

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Theorems.hex_60.hex_27.Thm_SoberonConvexBody_Cells_signCharacter_eq_prod
import Theorems.hex_e2.hex_53.Thm_SoberonConvexBody_SphereGeometry_closedSign_pos_mul
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.Cells
namespace SoberonConvexBody.Cells
theorem _root_.solution (q : Fin 4 -> E4)
    (I : Walsh4.Index) (r : Real) (hr : 0 < r) (x : E4) :
    signCharacter ⟨ q, fun _ => 0 ⟩ I (r • x) =
      signCharacter ⟨ q, fun _ => 0 ⟩ I x := by
  simp only [signCharacter_eq_prod, real_inner_smul_left]
  apply Finset.prod_congr rfl
  intro i _
  change SphereGeometry.closedSign (r * inner Real x (q i)) =
    SphereGeometry.closedSign (inner Real x (q i))
  exact SphereGeometry.closedSign_pos_mul r _ hr
end SoberonConvexBody.Cells

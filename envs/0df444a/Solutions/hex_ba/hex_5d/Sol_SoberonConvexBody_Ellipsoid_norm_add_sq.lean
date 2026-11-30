-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.norm_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:11:34.006702+00:00
-- url     : https://prove2.me/submissions/347c482f-411a-4418-b54c-3ef3fb1acc29

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.NearIdentity.equivalence_apply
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
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (x y : E4) :
    norm (x+y)^2 = norm x^2 + 2*inner Real x y + norm y^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_comm y x]
  ring
end SoberonConvexBody.Ellipsoid

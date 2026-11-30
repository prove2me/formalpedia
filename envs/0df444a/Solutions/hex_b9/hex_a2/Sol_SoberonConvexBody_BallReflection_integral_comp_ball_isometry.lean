-- Prove2me | solution 1 for SoberonConvexBody.BallReflection.integral_comp_ball_isometry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:57:56.312579+00:00
-- url     : https://prove2.me/submissions/16637d92-3ef1-4229-82ee-49606fb42021

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
attribute [local simp] SoberonConvexBody.Ellipsoid.ambientCharacter_sphere
attribute [local simp] SoberonConvexBody.NearIdentity.equivalence_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty
attribute [local simp] SoberonConvexBody.radialMeasure_zero


attribute [local simp] SoberonConvexBody.BallReflection.reflection_apply

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal
namespace SoberonConvexBody.BallReflection
theorem _root_.solution (e : E4 ≃ₗᵢ[Real] E4) (f : E4 -> Real) :
    (∫ x, f (e x) ∂ballMeasure) = ∫ x, f x ∂ballMeasure := by
  let B : Set E4 := Metric.closedBall 0 1
  have hid (x : E4) : B.indicator (fun x => f (e x)) x = B.indicator f (e x) := by
    have hmem : e x ∈ B ↔ x ∈ B := by simp [B,Metric.mem_closedBall,dist_zero_right]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (hmem.mpr hx)]
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt hmem.mp hx)]
  calc
    (∫ x, f (e x) ∂ballMeasure) = ∫ x, B.indicator (fun x => f (e x)) x := by
      rw [integral_indicator measurableSet_closedBall]
      rfl
    _ = ∫ x, B.indicator f (e x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hid
    _ = ∫ x, B.indicator f x := e.measurePreserving.integral_comp
      e.toHomeomorph.measurableEmbedding (B.indicator f)
    _ = ∫ x, f x ∂ballMeasure := by
      rw [integral_indicator measurableSet_closedBall]
      rfl
end SoberonConvexBody.BallReflection

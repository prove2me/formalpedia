-- Prove2me | solution 1 for SoberonConvexBody.BallCompactness.large_offset_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:06:02.900511+00:00
-- url     : https://prove2.me/submissions/bb822197-7300-43f3-b553-9a3fc9bd7b4d

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
import Theorems.hex_7b.hex_e7.Thm_SoberonConvexBody_BallCompactness_cfg_param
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
attribute [local simp] SoberonConvexBody.BallReflection.reflection_apply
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


attribute [local simp] SoberonConvexBody.BallCompactness.cfg_param

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection
namespace SoberonConvexBody.BallCompactness
theorem _root_.solution (a : E4) (ha : norm a=1) (t : Real) (ht : 2 < |t|) :
    |∫ x, single a t x ∂ballMeasure|=ballVolume := by
  have hbound : ∀ᵐ x ∂ballMeasure, |inner Real x a| ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    have hxnorm : norm x ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    have h := abs_real_inner_le_norm x a
    rw [ha,mul_one] at h
    exact h.trans hxnorm
  rcases lt_or_ge t 0 with hneg | hpos
  · rw [abs_of_neg hneg] at ht
    have he : single a t =ᵐ[ballMeasure] (fun _ => (1 : Real)) := by
      filter_upwards [hbound] with x hx
      have h := abs_le.mp hx
      exact if_pos (by linarith)
    rw [integral_congr_ae he]
    simp [ballVolume,integral_const,smul_eq_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  · rw [abs_of_nonneg hpos] at ht
    have he : single a t =ᵐ[ballMeasure] (fun _ => (-1 : Real)) := by
      filter_upwards [hbound] with x hx
      have h := abs_le.mp hx
      exact if_neg (by linarith)
    rw [integral_congr_ae he]
    simp [ballVolume,integral_const,smul_eq_mul,abs_of_nonneg ENNReal.toReal_nonneg]
end SoberonConvexBody.BallCompactness

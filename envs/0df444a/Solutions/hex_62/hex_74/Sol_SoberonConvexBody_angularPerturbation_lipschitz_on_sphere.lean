-- Prove2me | solution 1 for SoberonConvexBody.angularPerturbation_lipschitz_on_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:09:01.638218+00:00
-- url     : https://prove2.me/submissions/ebf84196-337e-4981-9fa7-28d84665d41f

import Mathlib
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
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
import Theorems.hex_c6.hex_d0.Thm_SoberonConvexBody_angularPerturbation_lipschitzOn_unitBall
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
attribute [local simp] SoberonConvexBody.BallCompactness.cfg_param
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



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
namespace SoberonConvexBody
theorem _root_.solution (tau : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ u v : E4, ‖u‖ = 1 → ‖v‖ = 1 →
        |angularPerturbation tau v - angularPerturbation tau u| ≤
          L * ‖v - u‖ := by
  rcases angularPerturbation_lipschitzOn_unitBall tau with ⟨K, hK⟩
  refine ⟨(K : ℝ), NNReal.coe_nonneg K, ?_⟩
  intro u v hu hv
  have huB : u ∈ Metric.closedBall (0 : E4) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, hu]
  have hvB : v ∈ Metric.closedBall (0 : E4) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, hv]
  have h := hK.dist_le_mul v hvB u huB
  rw [Real.dist_eq, dist_eq_norm] at h
  exact h
end SoberonConvexBody

-- Prove2me | solution 1 for SoberonConvexBody.supportBody_ball_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:51:45.669136+00:00
-- url     : https://prove2.me/submissions/b2b4f68e-4dd2-4bf3-8945-1661727e6b29

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_d8.hex_98.Thm_SoberonConvexBody_norm_direction
import Theorems.hex_ff.hex_ae.Thm_SoberonConvexBody_inner_direction
import Theorems.hex_d3.hex_ac.Thm_SoberonConvexBody_support_perturbation_abs_le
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
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution
    {tau eps M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M) :
    Metric.closedBall (0 : E4) (1 - |eps| * M / 4) ⊆ supportBody tau eps ∧
    supportBody tau eps ⊆ Metric.closedBall (0 : E4) (1 + |eps| * M / 4) := by
  constructor
  · intro x hx
    have hnx : ‖x‖ ≤ 1 - |eps| * M / 4 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    intro u hu
    have hinner : inner ℝ x u ≤ ‖x‖ := by
      have h := real_inner_le_norm x u
      simpa [hu] using h
    have habs := support_perturbation_abs_le hM hbound (eps := eps) hu
    have hlower : -(|eps| * M / 4) ≤
        (eps / 4) * angularPerturbation tau u := (neg_le_of_abs_le habs)
    linarith
  · intro x hx
    by_cases hx0 : x = 0
    · subst x
      simp only [Metric.mem_closedBall, dist_self]
      positivity
    · let u : E4 := direction x
      have hu : ‖u‖ = 1 := norm_direction hx0
      have hsupport := hx u hu
      have habs := support_perturbation_abs_le hM hbound (eps := eps) hu
      have hupper : (eps / 4) * angularPerturbation tau u ≤
          |eps| * M / 4 := le_of_abs_le habs
      have hinner : inner ℝ x u = ‖x‖ := inner_direction hx0
      rw [hinner] at hsupport
      have hnorm : ‖x‖ ≤ 1 + |eps| * M / 4 := by linarith
      simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
end SoberonConvexBody

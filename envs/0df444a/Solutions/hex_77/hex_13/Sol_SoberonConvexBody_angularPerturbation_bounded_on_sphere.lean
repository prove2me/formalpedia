-- Prove2me | solution 1 for SoberonConvexBody.angularPerturbation_bounded_on_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:49:56.483509+00:00
-- url     : https://prove2.me/submissions/68400631-f573-4aa2-b0fc-2f5a11c27ad9

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_54.hex_b4.Thm_SoberonConvexBody_continuous_angularPerturbation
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
theorem _root_.solution (tau : ℝ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M := by
  have hK : IsCompact (Metric.sphere (0 : E4) 1) := isCompact_sphere _ _
  have hcont : ContinuousOn (fun u : E4 => |angularPerturbation tau u|)
      (Metric.sphere (0 : E4) 1) :=
    (continuous_angularPerturbation tau).abs.continuousOn
  have hb : BddAbove ((fun u : E4 => |angularPerturbation tau u|) ''
      Metric.sphere (0 : E4) 1) := hK.bddAbove_image hcont
  rcases hb with ⟨a, ha⟩
  refine ⟨max 1 a, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro u hu
  have hus : u ∈ Metric.sphere (0 : E4) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hu
  have himg : |angularPerturbation tau u| ∈
      (fun v : E4 => |angularPerturbation tau v|) '' Metric.sphere (0 : E4) 1 :=
    ⟨u, hus, rfl⟩
  exact (ha himg).trans (le_max_right _ _)
end SoberonConvexBody

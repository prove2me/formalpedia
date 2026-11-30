-- Prove2me | solution 1 for SoberonConvexBody.map_fst_restrict_radialProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:51:35.535129+00:00
-- url     : https://prove2.me/submissions/649bc165-1e77-471b-a016-2269cb15fc83

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_e0.hex_df.Thm_SoberonConvexBody_volumeIoiPow_three_radialSlice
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
    (a : Metric.sphere (0 : E4) 1 → ℝ)
    (ha : Measurable a) (hpos : ∀ u, 0 ≤ a u) :
    Measure.map Prod.fst
        ((volume.toSphere.prod (Measure.volumeIoiPow 3)).restrict
          {p : Metric.sphere (0 : E4) 1 × Set.Ioi (0 : ℝ) |
            (p.2 : ℝ) ^ 4 ≤ a p.1}) =
      volume.toSphere.withDensity
        (fun u => (Real.toNNReal (a u / 4) : ENNReal)) := by
  let S : Set (Metric.sphere (0 : E4) 1 × Set.Ioi (0 : ℝ)) :=
    {p | (p.2 : ℝ) ^ 4 ≤ a p.1}
  have hS : MeasurableSet S := by
    dsimp [S]
    measurability
  apply Measure.ext
  intro T hT
  rw [Measure.map_apply measurable_fst hT]
  rw [Measure.restrict_apply (measurable_fst hT)]
  rw [Measure.prod_apply ((measurable_fst hT).inter hS)]
  rw [withDensity_apply _ hT]
  rw [← lintegral_indicator hT]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ T
  · have hpre :
        Prod.mk u ⁻¹' (Prod.fst ⁻¹' T ∩ S) =
          {r : Set.Ioi (0 : ℝ) | (r : ℝ) ^ 4 ≤ a u} := by
      ext r
      simp [S, hu]
    rw [hpre, volumeIoiPow_three_radialSlice (a u) (hpos u)]
    simp [hu, ENNReal.ofReal]
  · have hpre : Prod.mk u ⁻¹' (Prod.fst ⁻¹' T ∩ S) = ∅ := by
      ext r
      simp [S, hu]
    rw [hpre]
    simp [hu]
end SoberonConvexBody

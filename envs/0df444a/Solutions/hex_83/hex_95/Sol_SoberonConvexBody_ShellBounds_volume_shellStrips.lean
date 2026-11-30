-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.volume_shellStrips
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:53:30.443745+00:00
-- url     : https://prove2.me/submissions/f45294e0-6569-464f-97bb-0191cfc87cec

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Theorems.hex_7e.hex_b7.Thm_SoberonConvexBody_ShellBounds_volume_eq_polar_preimage
import Theorems.hex_ef.hex_46.Thm_SoberonConvexBody_ShellBounds_volumeIoiPow_radialBand
import Theorems.hex_3f.hex_de.Thm_SoberonConvexBody_ShellBounds_measurableSet_shellStrips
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
import Theorems.hex_4e.hex_9f.Thm_SoberonConvexBody_direction_pos_smul_unitSphere
import Theorems.hex_1b.hex_49.Thm_SoberonConvexBody_norm_pos_smul_unitSphere
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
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
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution (a b : Real) (ha : 0 ≤ a) (hab : a ≤ b)
    (q : Fin 4 -> E4) (h : Real) :
    volume (shellStrips a b q h) =
      sphereVolume (frameStrips q h) * ENNReal.ofReal ((b-a)/4) := by
  have hpre : ambientPolar ⁻¹' shellStrips a b q h =
      frameStrips q h ×ˢ radialBand a b := by
    ext p
    rcases p with ⟨u, r⟩
    simp only [Set.mem_preimage, shellStrips, Set.mem_setOf_eq, ambientPolar,
      norm_pos_smul_unitSphere, direction_pos_smul_unitSphere,
      Set.mem_prod, frameStrips, Set.mem_iUnion, radialBand]
    tauto
  rw [volume_eq_polar_preimage _ (measurableSet_shellStrips a b q h), hpre]
  change (sphereVolume.prod (Measure.volumeIoiPow 3))
    (frameStrips q h ×ˢ radialBand a b) = _
  rw [Measure.prod_prod, volumeIoiPow_radialBand a b ha hab]
end SoberonConvexBody.ShellBounds

-- Prove2me | solution 1 for SoberonConvexBody.abs_walsh_restrict_sub_le_symmDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:11:13.937308+00:00
-- url     : https://prove2.me/submissions/6745ce98-2ddb-4173-b553-5382205259bb

import Mathlib
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Theorems.hex_98.hex_f1.Thm_SoberonConvexBody_abs_cellWalsh_restrict_sub_le_symmDiff
import Theorems.hex_6e.hex_38.Thm_SoberonConvexBody_Cells_integral_signCharacter_eq_cellWalsh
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
    {A B : Set E4} (c : HyperplaneCfg) (I : Walsh4.Index)
    (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤)
    (hSD : volume (symmDiff A B) ≠ ⊤) :
    |walsh (volume.restrict A) c I - walsh (volume.restrict B) c I| ≤
      16 * volume.real (symmDiff A B) := by
  have hAlt : volume A < ⊤ := lt_top_iff_ne_top.mpr hA
  have hBlt : volume B < ⊤ := lt_top_iff_ne_top.mpr hB
  have : Fact (volume A < ⊤) := ⟨hAlt⟩
  have : Fact (volume B < ⊤) := ⟨hBlt⟩
  have : IsFiniteMeasure (volume.restrict A) :=
    MeasureTheory.Restrict.isFiniteMeasure volume
  have : IsFiniteMeasure (volume.restrict B) :=
    MeasureTheory.Restrict.isFiniteMeasure volume
  simp only [walsh]
  rw [Cells.integral_signCharacter_eq_cellWalsh,
    Cells.integral_signCharacter_eq_cellWalsh]
  exact abs_cellWalsh_restrict_sub_le_symmDiff c I hA hB hSD
end SoberonConvexBody

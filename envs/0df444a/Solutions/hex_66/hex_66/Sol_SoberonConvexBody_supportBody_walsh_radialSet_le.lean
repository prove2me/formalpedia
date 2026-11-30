-- Prove2me | solution 1 for SoberonConvexBody.supportBody_walsh_radialSet_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:19:53.767137+00:00
-- url     : https://prove2.me/submissions/6804308a-7fdf-4247-8009-b1b26a55673f

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
import Theorems.hex_ba.hex_22.Thm_SoberonConvexBody_radialSet_walsh_linearRadialSet_le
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
import Theorems.hex_f8.hex_34.Thm_SoberonConvexBody_angularPerturbation_zero
import Theorems.hex_a9.hex_65.Thm_SoberonConvexBody_direction_zero
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_71.hex_d2.Thm_SoberonConvexBody_shrunkenLinearRadialSet_subset_supportBody
import Theorems.hex_04.hex_41.Thm_SoberonConvexBody_supportBody_subset_linearRadialSet
import Theorems.hex_39.hex_ee.Thm_SoberonConvexBody_supportBody_walsh_linearRadialSet_le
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
attribute [local simp] SoberonConvexBody.angularPerturbation_zero
attribute [local simp] SoberonConvexBody.direction_zero
attribute [local simp] SoberonConvexBody.radialMeasure_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
namespace SoberonConvexBody
theorem _root_.solution
    {tau eps L M D : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hD0 : 0 ≤ D)
    (hDL : L^2 / 8 ≤ D) (hDM : M^2 ≤ D)
    (hlip : ∀ u v : E4, ‖u‖ = 1 → ‖v‖ = 1 →
      |angularPerturbation tau v - angularPerturbation tau u| ≤ L * ‖v - u‖)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 1)
    (heL : |eps| * L ≤ 1 / 8)
    (hsmallD : D * eps^2 ≤ 1 / 4)
    (hdelta : 2 * D * eps^2 < 1)
    (c : HyperplaneCfg) (I : Walsh4.Index) :
    |walsh (supportMeasure tau eps) c I -
      walsh (radialMeasure tau eps) c I| ≤
      256 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by
  have hinnerSupport :
      shrunkenLinearRadialSet tau eps D ⊆ supportBody tau eps :=
    shrunkenLinearRadialSet_subset_supportBody hL hM hlip hbound hDL heM heL
  have houterSupport :
      supportBody tau eps ⊆ linearRadialSet tau eps :=
    supportBody_subset_linearRadialSet tau eps
  have hsup := supportBody_walsh_linearRadialSet_le
    hM hD0 hbound (heM.trans (by norm_num)) hdelta
    hinnerSupport houterSupport c I
  have hrad := radialSet_walsh_linearRadialSet_le
    hM hD0 hDM hbound heM hsmallD hdelta c I
  have htri :
      |walsh (supportMeasure tau eps) c I - walsh (radialMeasure tau eps) c I| ≤
        |walsh (supportMeasure tau eps) c I -
          walsh (volume.restrict (linearRadialSet tau eps)) c I| +
        |walsh (radialMeasure tau eps) c I -
          walsh (volume.restrict (linearRadialSet tau eps)) c I| := by
    have h := abs_sub_le
      (walsh (supportMeasure tau eps) c I)
      (walsh (volume.restrict (linearRadialSet tau eps)) c I)
      (walsh (radialMeasure tau eps) c I)
    simpa [abs_sub_comm (walsh (volume.restrict (linearRadialSet tau eps)) c I)
      (walsh (radialMeasure tau eps) c I)] using h
  calc
    |walsh (supportMeasure tau eps) c I - walsh (radialMeasure tau eps) c I|
        ≤ |walsh (supportMeasure tau eps) c I -
            walsh (volume.restrict (linearRadialSet tau eps)) c I| +
          |walsh (radialMeasure tau eps) c I -
            walsh (volume.restrict (linearRadialSet tau eps)) c I| := htri
    _ ≤ (128 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2) +
          (128 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2) :=
      add_le_add hsup hrad
    _ = 256 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by ring
end SoberonConvexBody

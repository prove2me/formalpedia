-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.integral_coordinateCharacter_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:11:41.889645+00:00
-- url     : https://prove2.me/submissions/f7130296-8008-41ed-b611-93aa67ef1acb

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Theorems.hex_f0.hex_c2.Thm_SoberonConvexBody_SphereGeometry_integrable_coordinateCharacter
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_29.hex_ea.Thm_SoberonConvexBody_SphereGeometry_sum_cubeCharacter_nonempty
import Theorems.hex_f2.hex_69.Thm_SoberonConvexBody_SphereGeometry_coordinateCharacter_signChange
import Theorems.hex_19.hex_81.Thm_SoberonConvexBody_SphereGeometry_integral_cubeAverage
import Theorems.hex_31.hex_1e.Thm_SoberonConvexBody_SphereGeometry_ae_all_coordinates_ne_zero
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty


attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution
    (I : Finset (Fin 4)) (hI : I.Nonempty) :
    (∫ u, coordinateCharacter I u ∂ sphereVolume) = 0 := by
  have havg : cubeAverage (coordinateCharacter I) =ᵐ[sphereVolume] (fun _ => 0) := by
    filter_upwards [ae_all_coordinates_ne_zero] with u hu
    unfold cubeAverage
    simp_rw [coordinateCharacter_signChange I _ u hu]
    rw [← Finset.sum_mul, sum_cubeCharacter_nonempty I hI]
    ring
  rw [← integral_cubeAverage _ (integrable_coordinateCharacter I)]
  calc
    (∫ u, cubeAverage (coordinateCharacter I) u ∂ sphereVolume) =
        ∫ _u : UnitSphere, (0 : Real) ∂ sphereVolume := integral_congr_ae havg
    _ = 0 := by simp
end SoberonConvexBody.SphereGeometry

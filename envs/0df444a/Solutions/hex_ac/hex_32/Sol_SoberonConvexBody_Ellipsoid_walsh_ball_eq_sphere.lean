-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.walsh_ball_eq_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:00:26.138286+00:00
-- url     : https://prove2.me/submissions/4eb3b6f0-d976-42b5-92cf-6199bcddb54f

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Theorems.hex_ad.hex_59.Thm_SoberonConvexBody_Ellipsoid_measurable_ambientCharacter
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_bc.hex_3c.Thm_SoberonConvexBody_Ellipsoid_measurableSet_region
import Theorems.hex_7d.hex_a6.Thm_SoberonConvexBody_Ellipsoid_integral_region_character
import Theorems.hex_1b.hex_dc.Thm_SoberonConvexBody_Ellipsoid_map_affine_coordinates
import Theorems.hex_75.hex_82.Thm_LinearEquiv_continuous
import Theorems.hex_60.hex_27.Thm_SoberonConvexBody_Cells_signCharacter_eq_prod
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_1f.hex_3b.Thm_SoberonConvexBody_NearIdentity_jacobian_pos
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


attribute [local simp] SoberonConvexBody.Ellipsoid.ambientCharacter_sphere

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (c : HyperplaneCfg) (q : Fin 4 -> E4)
    (hq : IsONFrame q) (e : E4 ≃ₗ[Real] E4)
    (he : forall x, e x = normalMap hq c.normal x)
    (t : E4) (ht : forall i, t i = c.offset i) (hc : coeffC e t < 1)
    (I : Walsh4.Index) :
    walsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c I =
      (jacobian e / 4) *
        ∫ u : UnitSphere, coordinateCharacter I u * radius e t u ^ 4 ∂sphereVolume := by
  let B : Set E4 := Metric.closedBall 0 1
  let f : E4 -> Real := (region e t).indicator (ambientCharacter I)
  have hf : Measurable f := (measurable_ambientCharacter I).indicator (measurableSet_region e t)
  have hsign (x : E4) : Cells.signCharacter c I (hq.toIsometry x) =
      ambientCharacter I (e x-t) := by
    rw [Cells.signCharacter_eq_prod]
    unfold ambientCharacter
    apply Finset.prod_congr rfl
    intro i _
    simp only [PiLp.sub_apply,he,normalMap_apply,ht,closedSign,sub_nonneg]
  have hid (x : E4) : B.indicator (Cells.signCharacter c I) (hq.toIsometry x) = f (e x-t) := by
    have hm : hq.toIsometry x ∈ B ↔ e x-t ∈ region e t := by
      simp [B,Metric.mem_closedBall,dist_zero_right,region]
    by_cases hx : hq.toIsometry x ∈ B
    · rw [Set.indicator_of_mem hx]
      change _ = (region e t).indicator (ambientCharacter I) (e x-t)
      rw [Set.indicator_of_mem (hm.mp hx),hsign]
    · rw [Set.indicator_of_notMem hx]
      change _ = (region e t).indicator (ambientCharacter I) (e x-t)
      rw [Set.indicator_of_notMem (mt hm.mpr hx)]
  have hrot := hq.toIsometry.measurePreserving.integral_comp
    hq.toIsometry.toHomeomorph.measurableEmbedding (B.indicator (Cells.signCharacter c I))
  calc
    walsh (volume.restrict B) c I = ∫ x, B.indicator (Cells.signCharacter c I) x := by
      rw [integral_indicator measurableSet_closedBall]
      rfl
    _ = ∫ x, B.indicator (Cells.signCharacter c I) (hq.toIsometry x) := hrot.symm
    _ = ∫ x, f (e x-t) := by apply integral_congr_ae; exact Filter.Eventually.of_forall hid
    _ = ∫ y, f y ∂Measure.map (fun x => e x-t) volume :=
      (integral_map_of_stronglyMeasurable (e.continuous.sub continuous_const).measurable hf.stronglyMeasurable).symm
    _ = jacobian e * ∫ y, f y := by
      rw [map_affine_coordinates,integral_smul_measure]
      simp [ENNReal.toReal_ofReal (jacobian_pos e).le,smul_eq_mul]
    _ = jacobian e * ∫ y in region e t, ambientCharacter I y := by
      rw [show f = (region e t).indicator (ambientCharacter I) by rfl,
        integral_indicator (measurableSet_region e t)]
    _ = (jacobian e/4) * ∫ u : UnitSphere,
        coordinateCharacter I u * radius e t u ^ 4 ∂sphereVolume := by
      rw [integral_region_character e t hc I]
      ring
end SoberonConvexBody.Ellipsoid

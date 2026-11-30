-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.volume_eq_polar_preimage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:52:33.311261+00:00
-- url     : https://prove2.me/submissions/651ac615-0082-43d9-84d6-10c1d32b5de0

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Theorems.hex_ac.hex_54.Thm_SoberonConvexBody_ShellBounds_measurable_ambientPolar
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
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution (A : Set E4) (hA : MeasurableSet A) :
    volume A = polarVolume (ambientPolar ⁻¹' A) := by
  let e := homeomorphUnitSphereProd E4
  have hdim : Module.finrank Real E4 = 4 := by simp [E4]
  have hmap : Measure.map e (volume.comap (Subtype.val : ({0}ᶜ : Set E4) -> E4)) =
      polarVolume := by
    simpa [e, polarVolume, sphereVolume, hdim] using
      (volume : Measure E4).measurePreserving_homeomorphUnitSphereProd.map_eq
  have hpre : e ⁻¹' (ambientPolar ⁻¹' A) =
      (Subtype.val : ({0}ᶜ : Set E4) -> E4) ⁻¹' A := by
    ext x
    have he : ambientPolar (e x) = (x : E4) := by
      have hh := congrArg (fun y : ({0}ᶜ : Set E4) => (y : E4))
        (e.symm_apply_apply x)
      simpa only [e, homeomorphUnitSphereProd_symm_apply_coe, ambientPolar] using hh
    simp only [Set.mem_preimage, he]
  have himage : (Subtype.val : ({0}ᶜ : Set E4) -> E4) ''
      ((Subtype.val : ({0}ᶜ : Set E4) -> E4) ⁻¹' A) = A ∩ {0}ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hxA, hx0⟩
      exact ⟨⟨x, hx0⟩, hxA, rfl⟩
  symm
  calc
    polarVolume (ambientPolar ⁻¹' A)
        = (volume.comap (Subtype.val : ({0}ᶜ : Set E4) -> E4))
            (e ⁻¹' (ambientPolar ⁻¹' A)) := by
      rw [← hmap, Measure.map_apply e.continuous.measurable
        (measurable_ambientPolar hA)]
    _ = (volume.comap (Subtype.val : ({0}ᶜ : Set E4) -> E4))
          ((Subtype.val : ({0}ᶜ : Set E4) -> E4) ⁻¹' A) := by rw [hpre]
    _ = volume (A ∩ {0}ᶜ) := by
      rw [comap_subtype_coe_apply (measurableSet_singleton (0 : E4)).compl,
        himage]
    _ = volume A := by
      rw [← Measure.restrict_apply hA, restrict_compl_singleton]
end SoberonConvexBody.ShellBounds

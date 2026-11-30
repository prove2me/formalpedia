-- Prove2me | solution 1 for SoberonConvexBody.shrunkenLinearRadialSet_subset_supportBody
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:10:06.010916+00:00
-- url     : https://prove2.me/submissions/3b2c0485-36e0-4db6-a7f6-27558b0dfa0a

import Mathlib
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Theorems.hex_a3.hex_79.Thm_SoberonConvexBody_wulff_scalar_gap
import Theorems.hex_45.hex_06.Thm_SoberonConvexBody_angular_mixed_bound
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
import Theorems.hex_d8.hex_98.Thm_SoberonConvexBody_norm_direction
import Theorems.hex_c5.hex_33.Thm_SoberonConvexBody_norm_smul_direction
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
theorem _root_.solution
    {tau eps L M D : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hlip : ∀ u v : E4, ‖u‖ = 1 → ‖v‖ = 1 →
      |angularPerturbation tau v - angularPerturbation tau u| ≤ L * ‖v - u‖)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (hD : L^2 / 8 ≤ D)
    (heM : |eps| * M ≤ 1)
    (heL : |eps| * L ≤ 1 / 8) :
    shrunkenLinearRadialSet tau eps D ⊆ supportBody tau eps := by
  intro x hx v hv
  have hsupportPos : 0 ≤ 1 + (eps / 4) * angularPerturbation tau v := by
    have hf := hbound v hv
    have he : |eps| * |angularPerturbation tau v| ≤ 1 :=
      (mul_le_mul_of_nonneg_left hf (abs_nonneg eps)).trans heM
    have habs : |(eps / 4) * angularPerturbation tau v| ≤ 1 / 4 := by
      rw [abs_mul, abs_div]
      have : |(4 : ℝ)| = 4 := by norm_num
      rw [this]
      nlinarith
    nlinarith [neg_le_of_abs_le habs]
  by_cases hx0 : x = 0
  · subst x
    simpa using hsupportPos
  · let u : E4 := direction x
    have hu : ‖u‖ = 1 := norm_direction hx0
    have hr : ‖x‖ ≤
        1 + (eps / 4) * angularPerturbation tau u - D * eps^2 := by
      exact hx
    have hrepr : x = ‖x‖ • u := by
      symm
      exact norm_smul_direction hx0
    let t : ℝ := inner ℝ u v
    have ht1 : t ≤ 1 := by
      have h := real_inner_le_norm u v
      simpa [t, hu, hv] using h
    by_cases htpos : 0 < t
    · let d : ℝ := ‖v - u‖
      have hd0 : 0 ≤ d := norm_nonneg _
      have hd2 : d^2 = 2 * (1 - t) := by
        have h := norm_sub_sq_real v u
        rw [hv, hu] at h
        dsimp [d, t]
        nlinarith [real_inner_comm u v]
      have ha :
          |angularPerturbation tau v - t * angularPerturbation tau u| ≤
            L * d + M * (1 - t) := by
        simpa [t, d] using
          angular_mixed_bound hL hM hlip hbound hu hv
      have hgap := wulff_scalar_gap hL hM hD htpos ht1 hd0 hd2 ha heM heL
      have hrt : ‖x‖ * t ≤
          (1 + (eps / 4) * angularPerturbation tau u - D * eps^2) * t :=
        mul_le_mul_of_nonneg_right hr (le_of_lt htpos)
      rw [hrepr, real_inner_smul_left]
      dsimp [t] at hrt ⊢
      nlinarith
    · have ht : t ≤ 0 := le_of_not_gt htpos
      have hleft : inner ℝ x v ≤ 0 := by
        rw [hrepr, real_inner_smul_left]
        dsimp [t] at ht ⊢
        exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg x) ht
      exact hleft.trans hsupportPos
end SoberonConvexBody

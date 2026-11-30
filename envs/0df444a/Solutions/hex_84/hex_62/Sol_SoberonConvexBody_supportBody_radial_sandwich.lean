-- Prove2me | solution 1 for SoberonConvexBody.supportBody_radial_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:14:52.509151+00:00
-- url     : https://prove2.me/submissions/e9ab558c-d6b0-4420-aae3-ecfeb0c085d8

import Mathlib
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Theorems.hex_71.hex_d2.Thm_SoberonConvexBody_shrunkenLinearRadialSet_subset_supportBody
import Theorems.hex_62.hex_74.Thm_SoberonConvexBody_angularPerturbation_lipschitz_on_sphere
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
import Theorems.hex_77.hex_13.Thm_SoberonConvexBody_angularPerturbation_bounded_on_sphere
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_04.hex_41.Thm_SoberonConvexBody_supportBody_subset_linearRadialSet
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
theorem _root_.solution (tau : ℝ) :
    ∃ eps0 D : ℝ, 0 < eps0 ∧ 0 ≤ D ∧
      ∀ eps, |eps| < eps0 →
        shrunkenLinearRadialSet tau eps D ⊆ supportBody tau eps ∧
        supportBody tau eps ⊆ linearRadialSet tau eps := by
  rcases angularPerturbation_bounded_on_sphere tau with ⟨M, hM, hbound⟩
  rcases angularPerturbation_lipschitz_on_sphere tau with ⟨L, hL, hlip⟩
  let D : ℝ := L^2 / 8
  let eps0 : ℝ := min (1 / M) (1 / (8 * (L + 1)))
  have hLp : 0 < L + 1 := by linarith
  have hepsM : 0 < 1 / M := by positivity
  have hepsL : 0 < 1 / (8 * (L + 1)) := by positivity
  have heps0 : 0 < eps0 := by
    dsimp [eps0]
    exact lt_min hepsM hepsL
  have hD0 : 0 ≤ D := by
    dsimp [D]
    positivity
  refine ⟨eps0, D, heps0, hD0, ?_⟩
  intro eps heps
  have heMlt : |eps| * M < 1 := by
    have hsmall : |eps| < 1 / M :=
      lt_of_lt_of_le heps (by dsimp [eps0]; exact min_le_left _ _)
    have := mul_lt_mul_of_pos_right hsmall hM
    field_simp [ne_of_gt hM] at this
    exact this
  have heLlt : |eps| * L < 1 / 8 := by
    have hsmall : |eps| < 1 / (8 * (L + 1)) :=
      lt_of_lt_of_le heps (by dsimp [eps0]; exact min_le_right _ _)
    have hprod : |eps| * (L + 1) < 1 / 8 := by
      have := mul_lt_mul_of_pos_right hsmall hLp
      have hden : 8 * (L + 1) ≠ 0 := by positivity
      field_simp [hden] at this
      nlinarith
    have hmono : |eps| * L ≤ |eps| * (L + 1) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg eps)
    exact lt_of_le_of_lt hmono hprod
  constructor
  · apply shrunkenLinearRadialSet_subset_supportBody hL (le_of_lt hM)
      hlip hbound
    · dsimp [D]
      exact le_rfl
    · exact le_of_lt heMlt
    · exact le_of_lt heLlt
  · exact supportBody_subset_linearRadialSet tau eps
end SoberonConvexBody

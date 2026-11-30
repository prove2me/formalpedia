-- Prove2me | solution 1 for SoberonConvexBody.supportBody_radialSet_walsh_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:01.190992+00:00
-- url     : https://prove2.me/submissions/d94e5549-e363-48a4-8d24-d7e8b5f7b42e

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
import Theorems.hex_66.hex_66.Thm_SoberonConvexBody_supportBody_walsh_radialSet_le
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
import Theorems.hex_62.hex_74.Thm_SoberonConvexBody_angularPerturbation_lipschitz_on_sphere
import Theorems.hex_f8.hex_34.Thm_SoberonConvexBody_angularPerturbation_zero
import Theorems.hex_a9.hex_65.Thm_SoberonConvexBody_direction_zero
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
attribute [local simp] SoberonConvexBody.angularPerturbation_zero
attribute [local simp] SoberonConvexBody.direction_zero
attribute [local simp] SoberonConvexBody.radialMeasure_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
namespace SoberonConvexBody
theorem _root_.solution (tau : ℝ) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps, |eps| < eps0 → ∀ c I,
        |walsh (supportMeasure tau eps) c I -
          walsh (radialMeasure tau eps) c I| ≤ C * eps^2 := by
  rcases angularPerturbation_bounded_on_sphere tau with ⟨M, hM, hbound⟩
  rcases angularPerturbation_lipschitz_on_sphere tau with ⟨L, hL, hlip⟩
  let D : ℝ := L^2 / 8 + M^2 + 1
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hDL : L^2 / 8 ≤ D := by
    dsimp [D]
    nlinarith [sq_nonneg M]
  have hDM : M^2 ≤ D := by
    dsimp [D]
    nlinarith [sq_nonneg L]
  let eM : ℝ := 1 / M
  let eL : ℝ := 1 / (8 * (L + 1))
  let eD : ℝ := 1 / (4 * (D + 1))
  let eps0 : ℝ := min eM (min eL eD)
  let V : ℝ := volume.real (Metric.closedBall (0 : E4) (3 / 2))
  let C : ℝ := 256 * D * V + 1
  have heMpos : 0 < eM := by
    dsimp [eM]
    positivity
  have hLp : 0 < L + 1 := by linarith
  have heLpos : 0 < eL := by
    dsimp [eL]
    positivity
  have hDp : 0 < D + 1 := by linarith
  have heDpos : 0 < eD := by
    dsimp [eD]
    positivity
  have heps0 : 0 < eps0 := by
    dsimp [eps0]
    exact lt_min heMpos (lt_min heLpos heDpos)
  have hV : 0 ≤ V := by
    dsimp [V]
    exact measureReal_nonneg
  have hC : 0 < C := by
    dsimp [C]
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 256)
      (le_of_lt hD)) hV]
  refine ⟨eps0, C, heps0, hC, ?_⟩
  intro eps heps c I
  have heMsmall : |eps| < eM :=
    lt_of_lt_of_le heps (by dsimp [eps0]; exact min_le_left _ _)
  have heLsmall : |eps| < eL :=
    lt_of_lt_of_le heps (by
      dsimp [eps0]
      exact (min_le_right _ _).trans (min_le_left _ _))
  have heDsmall : |eps| < eD :=
    lt_of_lt_of_le heps (by
      dsimp [eps0]
      exact (min_le_right _ _).trans (min_le_right _ _))
  have h_eps_M : |eps| * M ≤ 1 := by
    have hmul := mul_lt_mul_of_pos_right heMsmall hM
    have hM0 : M ≠ 0 := ne_of_gt hM
    dsimp [eM] at hmul
    field_simp [hM0] at hmul
    exact le_of_lt hmul
  have h_eps_L : |eps| * L ≤ 1 / 8 := by
    have hprod : |eps| * (L + 1) < 1 / 8 := by
      have hmul := mul_lt_mul_of_pos_right heLsmall hLp
      have hden : 8 * (L + 1) ≠ 0 := by positivity
      dsimp [eL] at hmul
      field_simp [hden] at hmul
      nlinarith
    have hmono : |eps| * L ≤ |eps| * (L + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg eps)
    exact le_of_lt (hmono.trans_lt hprod)
  have hprodD : |eps| * (D + 1) < 1 / 4 := by
    have hmul := mul_lt_mul_of_pos_right heDsmall hDp
    have hden : 4 * (D + 1) ≠ 0 := by positivity
    dsimp [eD] at hmul
    field_simp [hden] at hmul
    nlinarith
  have hequarter : |eps| < 1 / 4 := by
    have hmono : |eps| ≤ |eps| * (D + 1) := by
      have hD1 : (1 : ℝ) ≤ D + 1 := by linarith
      simpa using mul_le_mul_of_nonneg_left hD1 (abs_nonneg eps)
    exact hmono.trans_lt hprodD
  have heDquarter : |eps| * D < 1 / 4 := by
    have hmono : |eps| * D ≤ |eps| * (D + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg eps)
    exact hmono.trans_lt hprodD
  have hDeps : D * eps^2 < 1 / 16 := by
    rw [← sq_abs]
    calc
      D * |eps|^2 = (|eps| * D) * |eps| := by ring
      _ ≤ (1 / 4) * |eps| :=
        mul_le_mul_of_nonneg_right (le_of_lt heDquarter) (abs_nonneg eps)
      _ < (1 / 4) * (1 / 4) :=
        mul_lt_mul_of_pos_left hequarter (by norm_num)
      _ = 1 / 16 := by norm_num
  have hsmallD : D * eps^2 ≤ 1 / 4 := by linarith
  have hdelta : 2 * D * eps^2 < 1 := by nlinarith
  have hraw := supportBody_walsh_radialSet_le
    hL (le_of_lt hM) (le_of_lt hD) hDL hDM hlip hbound
    h_eps_M h_eps_L hsmallD hdelta c I
  have hcoef : 256 * D * V ≤ C := by
    dsimp [C]
    linarith
  have heps2 : 0 ≤ eps^2 := sq_nonneg eps
  calc
    |walsh (supportMeasure tau eps) c I - walsh (radialMeasure tau eps) c I|
        ≤ 256 * D * V * eps^2 := by simpa [V] using hraw
    _ ≤ C * eps^2 := mul_le_mul_of_nonneg_right hcoef heps2
end SoberonConvexBody

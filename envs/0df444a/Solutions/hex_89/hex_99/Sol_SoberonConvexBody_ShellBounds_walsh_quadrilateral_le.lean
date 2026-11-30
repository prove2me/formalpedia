-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.walsh_quadrilateral_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:53:41.484926+00:00
-- url     : https://prove2.me/submissions/34e22b93-a22a-40a8-a222-bbf5ddfa3198

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Theorems.hex_83.hex_29.Thm_SoberonConvexBody_ShellBounds_integrable_signCharacter_restrict
import Theorems.hex_3e.hex_73.Thm_SoberonConvexBody_ShellBounds_integrable_indicator_const_finite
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
theorem _root_.solution (A B E : Set E4)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) (hEf : volume E ≠ ⊤)
    (c d : HyperplaneCfg) (I : Walsh4.Index)
    (hsupport : forall x, x ∈ symmDiff A B ->
      Cells.signCharacter c I x ≠ Cells.signCharacter d I x -> x ∈ E) :
    |(walsh (volume.restrict A) c I - walsh (volume.restrict B) c I) -
      (walsh (volume.restrict A) d I - walsh (volume.restrict B) d I)|
      ≤ 2 * volume.real E := by
  classical
  let f := Cells.signCharacter c I
  let g := Cells.signCharacter d I
  let F : E4 -> Real := fun x =>
    (A.indicator f x - B.indicator f x) - (A.indicator g x - B.indicator g x)
  have hIAf : Integrable (A.indicator f) volume :=
    (integrable_indicator_iff hA).mpr (integrable_signCharacter_restrict A hAf c I)
  have hIBf : Integrable (B.indicator f) volume :=
    (integrable_indicator_iff hB).mpr (integrable_signCharacter_restrict B hBf c I)
  have hIAg : Integrable (A.indicator g) volume :=
    (integrable_indicator_iff hA).mpr (integrable_signCharacter_restrict A hAf d I)
  have hIBg : Integrable (B.indicator g) volume :=
    (integrable_indicator_iff hB).mpr (integrable_signCharacter_restrict B hBf d I)
  have hIF : Integrable F volume := (hIAf.sub hIBf).sub (hIAg.sub hIBg)
  have hIK := integrable_indicator_const_finite E hE hEf 2
  have hfg (x : E4) : |f x - g x| ≤ 2 := by
    calc
      |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
      _ = 2 := by norm_num [f, g, Cells.signCharacter, Walsh4.abs_char]
  have hpoint : forall x, norm (F x) ≤ E.indicator (fun _ => (2 : Real)) x := by
    intro x
    have hformula : F x = ((if x ∈ A then (1 : Real) else 0) -
        (if x ∈ B then (1 : Real) else 0)) * (f x - g x) := by
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
        simp [F, hxA, hxB] <;> ring
    by_cases hxE : x ∈ E
    · rw [Set.indicator_of_mem hxE, Real.norm_eq_abs, hformula, abs_mul]
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
      · simp [hxA, hxB]
      · simpa [hxA, hxB] using hfg x
      · simpa [hxA, hxB] using hfg x
      · simp [hxA, hxB]
    · have hzero : F x = 0 := by
        by_cases hfg0 : f x = g x
        · rw [hformula, hfg0, sub_self, mul_zero]
        · have hsd : x ∉ symmDiff A B := fun hx => hxE (hsupport x hx hfg0)
          rw [Set.mem_symmDiff] at hsd
          by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
            simp_all [hformula]
      simp [hxE, hzero]
  have hIntegral : (∫ x, F x) =
      (walsh (volume.restrict A) c I - walsh (volume.restrict B) c I) -
      (walsh (volume.restrict A) d I - walsh (volume.restrict B) d I) := by
    have h1 : (∫ x, A.indicator f x - B.indicator f x) = walsh (volume.restrict A) c I - walsh (volume.restrict B) c I := by
      rw [integral_sub hIAf hIBf, integral_indicator hA, integral_indicator hB]
      rfl
    have h2 : (∫ x, A.indicator g x - B.indicator g x) = walsh (volume.restrict A) d I - walsh (volume.restrict B) d I := by
      rw [integral_sub hIAg hIBg, integral_indicator hA, integral_indicator hB]
      rfl
    have hF_eq : F = (fun x => A.indicator f x - B.indicator f x) - (fun x => A.indicator g x - B.indicator g x) := rfl
    have hF_int : (∫ x, F x) = (∫ x, A.indicator f x - B.indicator f x) - (∫ x, A.indicator g x - B.indicator g x) := by
      conv_lhs => rw [hF_eq]
      exact integral_sub (hIAf.sub hIBf) (hIAg.sub hIBg)
    rw [hF_int, h1, h2]
  rw [← hIntegral]
  calc
    |∫ x, F x| = norm (∫ x, F x) := by rw [Real.norm_eq_abs]
    _ ≤ ∫ x, norm (F x) := norm_integral_le_integral_norm _
    _ ≤ ∫ x, E.indicator (fun _ => (2 : Real)) x := integral_mono hIF.norm hIK hpoint
    _ = 2 * volume.real E := by
      rw [integral_indicator hE]
      simp [Measure.real, smul_eq_mul, mul_comm]
end SoberonConvexBody.ShellBounds

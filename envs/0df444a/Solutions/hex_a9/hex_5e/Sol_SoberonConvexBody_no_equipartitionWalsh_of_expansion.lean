-- Prove2me | solution 1 for SoberonConvexBody.no_equipartitionWalsh_of_expansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:13:45.718137+00:00
-- url     : https://prove2.me/submissions/2ad49292-709b-45d1-ba8e-1603317608a1

import Mathlib
import Definitions.hex_5d.hex_21.Def_SoberonConvexBody_SupportExpansion
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_30.hex_c9.Def_SoberonConvexBody_Main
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
    {μ : Measure E4} {tau eps C m : ℝ}
    (heps : eps ≠ 0)
    (_hC : 0 < C) (_hm : 0 < m)
    (hbound : ∀ q : Fin 4 → E4, Tensors.IsONFrame q →
      m ≤ ‖scaledObstruction tau q‖)
    (hexp : ∀ c,
      UnitCfg c →
      (∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
        walsh μ c I = 0) →
      ∃ q : Fin 4 → E4,
        Tensors.IsONFrame q ∧
        ‖highWalsh μ c - eps • scaledObstruction tau q‖ ≤ C * eps^2)
    (hnum : C * |eps| < m) :
    ∀ c, UnitCfg c → ¬ EquipartitionWalsh μ c := by
  intro c hunit heq
  have hlow : ∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
      walsh μ c I = 0 := by
    intro I hI _
    exact heq I hI
  rcases hexp c hunit hlow with ⟨q, hq, hrem⟩
  have hhighzero : highWalsh μ c = 0 := by
    ext i
    fin_cases i
    · simp only [highWalsh, PiLp.toLp_apply]
      exact heq {1, 2, 3} (by decide)
    · simp only [highWalsh, PiLp.toLp_apply]
      exact heq {0, 2, 3} (by decide)
    · simp only [highWalsh, PiLp.toLp_apply]
      exact heq {0, 1, 3} (by decide)
    · simp only [highWalsh, PiLp.toLp_apply]
      exact heq {0, 1, 2} (by decide)
    · simp only [highWalsh, PiLp.toLp_apply]
      exact heq {0, 1, 2, 3} (by decide)
  rw [hhighzero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs] at hrem
  have hmain : |eps| * m ≤ C * eps^2 :=
    (mul_le_mul_of_nonneg_left (hbound q hq) (abs_nonneg eps)).trans hrem
  have hepspos : 0 < |eps| := abs_pos.mpr heps
  have hsquare : eps^2 = |eps|^2 := by nlinarith [sq_abs eps]
  rw [hsquare] at hmain
  have : m ≤ C * |eps| := by nlinarith
  linarith
end SoberonConvexBody

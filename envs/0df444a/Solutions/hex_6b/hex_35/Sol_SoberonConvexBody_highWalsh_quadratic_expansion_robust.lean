-- Prove2me | solution 1 for SoberonConvexBody.highWalsh_quadratic_expansion_robust
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:15:13.680601+00:00
-- url     : https://prove2.me/submissions/ae9970fc-c87c-422b-8669-3917838ed67c

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
import Theorems.hex_78.hex_05.Thm_SoberonConvexBody_low_walsh_localization_robust
import Theorems.hex_95.hex_db.Thm_SoberonConvexBody_ball_high_quadratic_flatness
import Theorems.hex_36.hex_0b.Thm_SoberonConvexBody_radial_shell_stability
import Theorems.hex_7b.hex_e7.Thm_SoberonConvexBody_BallCompactness_cfg_param
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_6d.hex_9a.Thm_SoberonConvexBody_Tensors_IsONFrame_norm_eq_one
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_5a.hex_62.Thm_SoberonConvexBody_highWalsh_centered_onFrame
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_b7.hex_46.Thm_SoberonConvexBody_radial_rhs_positive_small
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
open scoped BigOperators
namespace SoberonConvexBody
theorem _root_.solution
    (tau A : ℝ) (hA : 0 ≤ A) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps c,
        |eps| < eps0 → UnitCfg c →
        (∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
          |walsh (radialMeasure tau eps) c I| ≤ A * eps^2) →
        ∃ q : Fin 4 → E4,
          Tensors.IsONFrame q ∧
          ‖highWalsh (radialMeasure tau eps) c -
            eps • scaledObstruction tau q‖ ≤ C * eps^2 := by
  rcases low_walsh_localization_robust tau A hA with
    ⟨epsL, CL, hepsL, hCL, hloc⟩
  rcases ball_high_quadratic_flatness with
    ⟨delta, CB, hdelta, hCB, hball⟩
  rcases radial_shell_stability tau CL hCL with
    ⟨epsS, CS, hepsS, hCS, hshell⟩
  rcases radial_rhs_positive_small tau with ⟨epsP, hepsP, hpos⟩
  let eps0 : ℝ := min (min (min epsL epsS) (delta / CL)) epsP
  let C : ℝ := CB * CL^2 + CS
  have heps0 : 0 < eps0 := by
    dsimp [eps0]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨eps0, C, heps0, hC, ?_⟩
  intro eps c heps hunit hlow
  have hepsL' : |eps| < epsL := lt_of_lt_of_le heps (by
    dsimp [eps0]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  rcases hloc eps c hepsL' hunit hlow with
    ⟨q, hq, hoff, hnormal⟩
  have hepsS' : |eps| < epsS := lt_of_lt_of_le heps (by
    dsimp [eps0]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hd : CL * |eps| < delta := by
    have hratio : |eps| < delta / CL := lt_of_lt_of_le heps (by
      dsimp [eps0]
      exact (min_le_left _ _).trans (min_le_right _ _))
    calc
      CL * |eps| < CL * (delta / CL) :=
        mul_lt_mul_of_pos_left hratio hCL
      _ = delta := by field_simp [ne_of_gt hCL]
  have hballBound := hball (CL * |eps|) c q
    (mul_nonneg (le_of_lt hCL) (abs_nonneg eps)) hd hunit hq hoff hnormal
  have hshellBound := hshell eps c q hepsS' hunit hq hoff hnormal
  have hepsP' : |eps| < epsP := lt_of_lt_of_le heps (by
    dsimp [eps0]
    exact min_le_right _ _)
  have hcenter :
      highWalsh (radialMeasure tau eps) ⟨q, fun _ => 0⟩ =
        eps • scaledObstruction tau q := by
    apply highWalsh_centered_onFrame tau eps q hq
    intro u hu
    exact (hpos eps hepsP' u hu).le
  have hqUnit : UnitCfg ⟨q, fun _ => 0⟩ := fun i => hq.norm_eq_one i
  have hballCenterBound := hball 0 ⟨q, fun _ => 0⟩ q
    (le_refl 0) hdelta hqUnit hq (by simp) (by simp)
  have hballCenter :
      highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1))
        ⟨q, fun _ => 0⟩ = 0 := by
    have h : ‖highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) ⟨q, fun _ => 0⟩‖ ≤ 0 := by
      simpa using hballCenterBound
    exact norm_le_zero_iff.mp h
  refine ⟨q, hq, ?_⟩
  have hdecomp :
      highWalsh (radialMeasure tau eps) c - eps • scaledObstruction tau q =
        highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c +
        ((highWalsh (radialMeasure tau eps) c -
            highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c) -
          (highWalsh (radialMeasure tau eps) ⟨q, fun _ => 0⟩ -
            highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1))
              ⟨q, fun _ => 0⟩)) := by
    rw [hcenter, hballCenter]
    module
  rw [hdecomp]
  calc
    ‖highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c +
        ((highWalsh (radialMeasure tau eps) c -
            highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c) -
          (highWalsh (radialMeasure tau eps) ⟨q, fun _ => 0⟩ -
            highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1))
              ⟨q, fun _ => 0⟩))‖
        ≤ ‖highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c‖ +
          ‖(highWalsh (radialMeasure tau eps) c -
              highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c) -
            (highWalsh (radialMeasure tau eps) ⟨q, fun _ => 0⟩ -
              highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1))
                ⟨q, fun _ => 0⟩)‖ := norm_add_le _ _
    _ ≤ CB * (CL * |eps|)^2 + CS * eps^2 := add_le_add hballBound hshellBound
    _ = C * eps^2 := by
      dsimp [C]
      rw [mul_pow, sq_abs]
      ring
end SoberonConvexBody

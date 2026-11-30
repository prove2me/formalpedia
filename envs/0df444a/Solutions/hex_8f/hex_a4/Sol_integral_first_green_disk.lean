-- Prove2me | solution 1 for integral_first_green_disk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:04.392794+00:00
-- url     : https://prove2.me/submissions/6a6acbe7-5210-41c9-ac17-d0256359cba5

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_a1.hex_b2.Thm_laplacian_eq_fderiv_fderiv_real
public import Theorems.hex_d5.hex_f2.Thm_hasFDerivAt_fderiv_apply
public import Theorems.hex_a6.hex_8e.Thm_exists_bound_closedBall
public import Theorems.hex_ba.hex_f2.Thm_continuousOn_laplacian_of_contDiffOn
public import Theorems.hex_85.hex_54.Thm_integral_div_disk_zero
public import Theorems.hex_14.hex_86.Thm_norm_clm_sq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {O : Set ℂ} (hO : IsOpen O) (hDO : closedBall (0 : ℂ) 1 ⊆ O)
    {W : ℂ → ℝ} (hW : ContDiffOn ℝ 2 W O) (hW0 : ∀ z ∈ sphere (0 : ℂ) 1, W z = 0) :
    ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ W z‖ ^ 2 = -∫ z in ball (0 : ℂ) 1, W z * Laplacian.laplacian W z := by
  have hDcl : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hWD : ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 W z := fun z hz =>
    hW.contDiffAt (hO.mem_nhds (hDO (hDcl hz)))
  have hW1 : ContDiffOn ℝ 1 W O := hW.of_le (by norm_num)
  set P : ℂ → ℂ → ℝ := fun v z => W z * fderiv ℝ W z v
  have hP1 : ∀ v, ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 1 (P v) z := fun v z hz =>
    ((hWD z hz).of_le (by norm_num)).mul
      (((hWD z hz).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
  have hfd : ∀ v, ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (P v) z v =
      fderiv ℝ W z v * fderiv ℝ W z v + W z * fderiv ℝ (fderiv ℝ W) z v v := by
    intro v z hz
    have hWd := ((hWD z hz).differentiableAt (by norm_num)).hasFDerivAt
    have h := hWd.mul (hasFDerivAt_fderiv_apply (hWD z hz) v)
    have e : P v = W * fun y => fderiv ℝ W y v := rfl
    rw [e, h.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  have hdiv : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (P 1) z 1 + fderiv ℝ (P Complex.I) z Complex.I =
      ‖fderiv ℝ W z‖ ^ 2 + W z * Laplacian.laplacian W z := by
    intro z hz
    rw [hfd 1 z hz, hfd _ z hz, norm_clm_sq, laplacian_eq_fderiv_fderiv_real W]
    ring
  have hPc : ∀ v, ContinuousOn (P v) (closedBall 0 1) := fun v =>
    (hW1.continuousOn.mul ((hW1.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply
      continuousOn_const)).mono hDO
  obtain ⟨AW, hAW0, hAW⟩ := exists_bound_closedBall (hW1.continuousOn.mono hDO)
  obtain ⟨AL, hAL0, hAL⟩ :=
    exists_bound_closedBall ((continuousOn_laplacian_of_contDiffOn hO hW).mono hDO)
  have hGc : ContinuousOn (fun z => ‖fderiv ℝ W z‖) (closedBall 0 1) :=
    ((hW1.continuousOn_fderiv_of_isOpen hO le_rfl).norm).mono hDO
  obtain ⟨AG, hAG0, hAG⟩ := exists_bound_closedBall hGc
  have h0 := integral_div_disk_zero hP1 hPc (fun v z hz => by simp [P, hW0 z hz])
    (K := AG ^ 2 + AW * AL) fun z hz => by
      rw [hdiv z hz]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hAG z (hDcl hz)) 2
      · rw [abs_mul]
        exact mul_le_mul (hAW z (hDcl hz)) (hAL z (hDcl hz)) (abs_nonneg _) hAW0
  rw [setIntegral_congr_fun measurableSet_ball hdiv] at h0
  have hi1 : IntegrableOn (fun z => ‖fderiv ℝ W z‖ ^ 2) (ball (0 : ℂ) 1) :=
    Integrable.of_bound ((hGc.mono hDcl).pow 2 |>.aestronglyMeasurable measurableSet_ball)
      (AG ^ 2) (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hAG z (hDcl hz)) 2)
  have hi2 : IntegrableOn (fun z => W z * Laplacian.laplacian W z) (ball (0 : ℂ) 1) :=
    Integrable.of_bound (((hW1.continuousOn.mono (hDcl.trans hDO)).mul
      ((continuousOn_laplacian_of_contDiffOn hO hW).mono (hDcl.trans hDO))).aestronglyMeasurable
        measurableSet_ball) (AW * AL) (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hAW z (hDcl hz)) (hAL z (hDcl hz)) (abs_nonneg _) hAW0)
  rw [integral_add hi1 hi2] at h0
  linarith

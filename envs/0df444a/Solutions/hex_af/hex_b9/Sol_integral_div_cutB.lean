-- Prove2me | solution 1 for integral_div_cutB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:50.927576+00:00
-- url     : https://prove2.me/submissions/1fe1edd9-8e9d-4818-acbf-e7ab654e8a52

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_25.hex_26.Thm_contDiff_cutB
public import Theorems.hex_eb.hex_36.Thm_integral_fderiv_apply_eq_zero
public import Theorems.hex_b1.hex_8e.Thm_cutB_eventually_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {t : ℝ} (ht : 0 < t) {P : ℂ → ℂ → ℝ}
    (hP : ∀ v, ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 1 (P v) z) :
    ∫ z in ball (0 : ℂ) 1, (fderiv ℝ (cutB t) z 1 * P 1 z +
      fderiv ℝ (cutB t) z Complex.I * P Complex.I z +
      cutB t z * (fderiv ℝ (P 1) z 1 + fderiv ℝ (P Complex.I) z Complex.I)) = 0 := by
  set Fv : ℂ → ℂ → ℝ := fun v z => cutB t z * P v z
  have hzero : ∀ v z, 1 ≤ ‖z‖ → Fv v =ᶠ[𝓝 z] fun _ => 0 := fun v z hz => by
    filter_upwards [cutB_eventually_zero ht hz] with y hy
    simp [Fv, hy]
  have hC1 : ∀ v, ContDiff ℝ 1 (Fv v) := fun v => by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact ((contDiff_cutB t).contDiffAt.of_le (by norm_cast)).mul (hP v z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (hzero v z (by simpa [mem_ball_zero_iff] using hz))
  have hcs : ∀ v, HasCompactSupport (Fv v) := fun v =>
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz =>
      (hzero v z (by rw [mem_closedBall_zero_iff, not_le] at hz; exact hz.le)).self_of_nhds
  have hint : ∀ v w, Integrable fun x => fderiv ℝ (Fv v) x w := fun v w =>
    ((hC1 v).continuous_fderiv (by norm_num) |>.clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hcs v).fderiv (𝕜 := ℝ) |>.comp_left (g := fun T : ℂ →L[ℝ] ℝ => T w) (by simp))
  have hsum : ∫ z, (fderiv ℝ (Fv 1) z 1 + fderiv ℝ (Fv Complex.I) z Complex.I) = 0 := by
    rw [integral_add (hint 1 1) (hint _ _), integral_fderiv_apply_eq_zero (hC1 1) (hcs 1),
      integral_fderiv_apply_eq_zero (hC1 _) (hcs _), add_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℂ) 1)] at hsum
  · rw [← hsum]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hβ := ((contDiff_cutB t).differentiable (by norm_cast)).differentiableAt
      (x := z) |>.hasFDerivAt
    have hd : ∀ v, fderiv ℝ (Fv v) z v =
        fderiv ℝ (cutB t) z v * P v z + cutB t z * fderiv ℝ (P v) z v := by
      intro v
      have hJ := ((hP v z hz).differentiableAt (by norm_num)).hasFDerivAt
      have e2 : Fv v = cutB t * P v := rfl
      rw [e2, (hβ.mul hJ).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    simp only [hd]
    ring
  · intro z hz
    have hz1 : 1 ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
    rw [(hzero 1 z hz1).fderiv_eq, (hzero Complex.I z hz1).fderiv_eq]
    simp

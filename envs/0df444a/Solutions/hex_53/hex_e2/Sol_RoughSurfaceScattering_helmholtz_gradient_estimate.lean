-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_gradient_estimate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:43:20.617834+00:00
-- url     : https://prove2.me/submissions/39de8367-16ed-4da3-84db-8238b3b8347b

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_ec.hex_d6.Thm_RoughSurfaceScattering_helmholtz_radial_mean

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (k r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ (V : Set R2) (w : R2 → ℂ), IsOpen V → ContDiffOn ℝ 2 w V →
      IsHelmholtzOn V k w → ∀ (x : R2) (M : ℝ), Metric.closedBall x r ⊆ V →
        (∀ y ∈ Metric.closedBall x r, ‖w y‖ ≤ M) → ‖fderiv ℝ w x‖ ≤ C * M := by
  obtain ⟨δ0, hδ0, hrm⟩ := helmholtz_radial_mean k
  set δ := min δ0 (r / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ0 (by linarith)
  have hδr : δ ≤ r / 2 := min_le_right _ _
  set h : ℝ → ℝ := fun s => Real.smoothTransition (1 - s / δ ^ 2) with hhdef
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hh_sm : ContDiff ℝ (⊤ : ℕ∞) h :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))
  have hh_nn : ∀ s, 0 ≤ h s := fun s => Real.smoothTransition.nonneg _
  have hh_z : ∀ s, δ ^ 2 ≤ s → h s = 0 := by
    intro s hs
    apply Real.smoothTransition.zero_of_nonpos
    have : 1 ≤ s / δ ^ 2 := by rw [le_div_iff₀ hδ2]; linarith
    linarith
  have hKr_cont : Continuous fun y : R2 => h (‖y‖ ^ 2) :=
    (hh_sm.continuous).comp (continuous_norm.pow 2)
  have hKr_supp : HasCompactSupport fun y : R2 => h (‖y‖ ^ 2) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : R2) δ)
    intro y hy
    apply hh_z
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    nlinarith [norm_nonneg y]
  have hpos : 0 < ∫ y : R2, h (‖y‖ ^ 2) := by
    apply hKr_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero hKr_supp
      (fun y => hh_nn _) (x := 0)
    simp [hhdef, Real.smoothTransition.one]
  obtain ⟨c, hc0, hc⟩ := hrm δ hδ (min_le_left _ _) h hh_sm hh_nn hh_z hpos
  -- the complex kernel
  set K : R2 → ℂ := fun y => ((h (‖y‖ ^ 2) : ℝ) : ℂ) with hKdef
  have hK_sm : ContDiff ℝ 1 K := by
    have : ContDiff ℝ 1 fun y : R2 => h (‖y‖ ^ 2) :=
      (hh_sm.of_le (by exact_mod_cast le_top)).comp (contDiff_norm_sq ℝ)
    exact Complex.ofRealCLM.contDiff.comp this
  have hK_supp : HasCompactSupport K := hKr_supp.comp_left Complex.ofReal_zero
  set L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  set DK := fderiv ℝ K
  have hDK_int : Integrable DK := by
    have hc1 : Continuous DK := hK_sm.continuous_fderiv (by norm_num)
    exact hc1.integrable_of_hasCompactSupport (hK_supp.fderiv (𝕜 := ℝ))
  refine ⟨‖c⁻¹‖ * ∫ t, ‖DK t‖, ?_⟩
  intro V w hV hw hH x M hxV hM
  set g : R2 → ℂ := (Metric.closedBall x r).indicator w with hgdef
  have hg_int : Integrable g := by
    rw [hgdef, integrable_indicator_iff measurableSet_closedBall]
    exact ((hw.continuousOn).mono hxV).integrableOn_compact (isCompact_closedBall x r)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM x (Metric.mem_closedBall_self hr.le))
  have hgM : ∀ z, ‖g z‖ ≤ M := by
    intro z
    by_cases hz : z ∈ Metric.closedBall x r
    · rw [hgdef, Set.indicator_of_mem hz]; exact hM z hz
    · rw [hgdef, Set.indicator_of_notMem hz]; simpa using hM0
  -- F = K ⋆ g
  set F := convolution K g L volume
  have hF : HasFDerivAt F (convolution DK g (ContinuousLinearMap.precompL R2 L) volume x) x :=
    hK_supp.hasFDerivAt_convolution_left L hK_sm hg_int.locallyIntegrable x
  have hloc : ∀ x' ∈ Metric.ball x (r / 2), w x' = c⁻¹ * F x' := by
    intro x' hx'
    have hsub : Metric.closedBall x' δ ⊆ V := by
      refine subset_trans (Metric.closedBall_subset_closedBall' ?_) hxV
      rw [Metric.mem_ball] at hx'
      have := dist_comm x x'; linarith
    have := hc V w hV hw hH x' hsub
    have hFe : F x' = ∫ y, (h (‖y‖ ^ 2) : ℂ) * w (x' - y) := by
      simp only [F, convolution, L, ContinuousLinearMap.mul_apply']
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun y => ?_)
      simp only [hKdef]
      by_cases hy : ‖y‖ < δ
      · have hm : x' - y ∈ Metric.closedBall x r := by
          rw [Metric.mem_closedBall, Metric.mem_ball] at *
          calc dist (x' - y) x ≤ dist (x' - y) x' + dist x' x := dist_triangle _ _ _
            _ ≤ r := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
        rw [hgdef, Set.indicator_of_mem hm]
      · rw [hh_z _ (by nlinarith [norm_nonneg y])]; simp
    rw [hFe, this, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have hev : w =ᶠ[𝓝 x] fun x' => c⁻¹ • F x' := by
    filter_upwards [Metric.ball_mem_nhds x (by linarith : (0:ℝ) < r / 2)] with x' hx'
    rw [hloc x' hx', smul_eq_mul]
  have hFd := (hF.const_smul c⁻¹).congr_of_eventuallyEq hev
  rw [hFd.fderiv, norm_smul]
  have hpt : ∀ (A : R2 →L[ℝ] ℂ) (b : ℂ), ‖ContinuousLinearMap.precompL R2 L A b‖ ≤ ‖A‖ * ‖b‖ := by
    intro A b
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have e : ContinuousLinearMap.precompL R2 L A b v = A v * b := by
      simp [ContinuousLinearMap.precompL, L, mul_comm]
    rw [e, norm_mul]
    calc ‖A v‖ * ‖b‖ ≤ ‖A‖ * ‖v‖ * ‖b‖ := by gcongr; exact A.le_opNorm v
      _ = _ := by ring
  have hb : ‖convolution DK g (ContinuousLinearMap.precompL R2 L) volume x‖ ≤
      (∫ t, ‖DK t‖) * M := by
    rw [convolution_def]
    calc _ ≤ ∫ t, ‖DK t‖ * M := by
          apply norm_integral_le_of_norm_le
          · exact hDK_int.norm.mul_const _
          · refine Filter.Eventually.of_forall (fun t => ?_)
            refine le_trans (hpt _ _) ?_
            gcongr; exact hgM _
      _ = _ := by rw [integral_mul_const]
  calc ‖c⁻¹‖ * ‖convolution DK g (ContinuousLinearMap.precompL R2 L) volume x‖
      ≤ ‖c⁻¹‖ * ((∫ t, ‖DK t‖) * M) := by gcongr
    _ = _ := by ring


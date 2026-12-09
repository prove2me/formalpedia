-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.uniformSmoothCutoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:19.847933+00:00
-- url     : https://prove2.me/submissions/594e5bb7-2270-44de-882f-fec2f4870493

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

open Filter Set Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f →
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) → (∀ y, |deriv f y| ≤ 1) →
      ∃ w : ℝ → ℝ,
        ContDiff ℝ 2 w ∧ (∀ y, 0 ≤ w y ∧ w y ≤ 1) ∧
        (∀ u v, |w u-w v| ≤ K*|u-v|) ∧
        (∀ y ≤ -(R+2), w y = 0) ∧ (∀ y ≥ R+2, w y = 0) ∧
        (∀ y, |y| ≤ R+1 → w y = f y) ∧
        (∀ y, |y| ≤ R → deriv w y = deriv f y) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨R+1,R+2,by linarith,by norm_num⟩
  have hc : ContDiff ℝ 2 (χ : ℝ → ℝ) := χ.contDiff
  have hc' : Continuous (deriv χ) := hc.continuous_deriv (by norm_num)
  obtain ⟨L,hL⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuousOn hc'.continuousOn
  have hL' (y : ℝ) : |deriv χ y| ≤ max 0 L := by
    by_cases h : y ∈ tsupport (deriv χ)
    · rw [← Real.norm_eq_abs]
      exact (hL y h).trans (le_max_right _ _)
    · have hzero : deriv χ y = 0 := Function.notMem_support.mp
        (fun h' => h (subset_closure h'))
      simp [hzero]
  refine ⟨max 0 L+1,by positivity,?_⟩
  intro f hf hfb hfd
  let w (y : ℝ) := χ y*f y
  have hw : ContDiff ℝ 2 w := hc.mul hf
  have hde (y : ℝ) : DifferentiableAt ℝ f y :=
    (hf.differentiable (by norm_num)) y
  have hcde (y : ℝ) : DifferentiableAt ℝ (χ : ℝ → ℝ) y :=
    (hc.differentiable (by norm_num)) y
  refine ⟨w,hw,?_,?_,?_,?_,?_,?_⟩
  · intro y
    exact ⟨mul_nonneg χ.nonneg (hfb y).1,
      (mul_le_mul χ.le_one (hfb y).2 (hfb y).1 zero_le_one).trans_eq (one_mul _)⟩
  · intro u v
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
    refine Convex.norm_image_sub_le_of_norm_deriv_le (f := w) (C := max 0 L+1)
      (fun z hz => (hw.differentiable (by norm_num)) z) (fun z hz => ?_)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ v) (mem_univ u)
    change ‖deriv ((χ : ℝ → ℝ) * f) z‖ ≤ _
    rw [deriv_mul (hcde z) (hde z)]
    calc
      _ ≤ ‖deriv χ z*f z‖+‖χ z*deriv f z‖ := norm_add_le _ _
      _ ≤ max 0 L+1 := by
        simp only [norm_mul,Real.norm_eq_abs, abs_of_nonneg (hfb z).1,
          abs_of_nonneg (χ.nonneg' z)]
        have h1 := mul_le_mul (hL' z) (hfb z).2 (hfb z).1 (le_max_left 0 L)
        have h2 : χ z * |deriv f z| ≤ (1 : ℝ) * 1 := mul_le_mul χ.le_one (hfd z) (abs_nonneg _) zero_le_one
        linarith
  · intro y hy
    have hz : χ y = 0 := χ.zero_of_le_dist (by
      simp only [χ,Real.dist_eq,sub_zero]
      exact (le_neg_of_le_neg hy).trans (neg_le_abs _))
    simp [w,hz]
  · intro y hy
    have hz : χ y = 0 := χ.zero_of_le_dist (by
      simp only [χ,Real.dist_eq,sub_zero]
      exact hy.trans (le_abs_self _))
    simp [w,hz]
  · intro y hy
    have h : y ∈ closedBall (0 : ℝ) χ.rIn := by
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,χ] using hy
    simp [w, χ.one_of_mem_closedBall h]
  · intro y hy
    have h : y ∈ ball (0 : ℝ) χ.rIn := by
      simp only [Metric.mem_ball,Real.dist_eq,sub_zero,χ]
      linarith
    have eqw : w =ᶠ[𝓝 y] f := (χ.eventuallyEq_one_of_mem_ball h).mono
      (fun z hz => by simp [w,show χ z = 1 from hz])
    exact eqw.deriv_eq

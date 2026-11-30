-- Prove2me | solution 1 for LL_Decomp119bLeavesA2.a2_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:13:47.649906+00:00
-- url     : https://prove2.me/submissions/2550ceb9-8321-444b-929a-947bf55a301e

import Mathlib
import Definitions.hex_67.hex_a4.Def_LL_Decomp119bLeavesA2_e
import Definitions.hex_38.hex_56.Def_LL_Decomp119bLeavesA2_fhat
import Definitions.hex_94.hex_60.Def_LL_Decomp119bLeavesA2_eta2

open MeasureTheory Set Real

namespace Sol_LL_Decomp119bLeavesA2

open LL_Decomp119bLeavesA2

open scoped FourierTransform

lemma a2c_eta2_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) : eta2 t = 0 := by
  unfold eta2
  split_ifs with h
  · have h1 : 1 < t := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with h' | h'
      · linarith
      · exact h'
    have hl : Real.log 2 < Real.log (2 * t) := Real.log_lt_log (by norm_num) (by linarith)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [abs_of_pos (by linarith)]
    rw [max_eq_right (by linarith)]
    ring
  · rfl

lemma a2c_eta2_abs_le (t : ℝ) : |eta2 t| ≤ 3 := by
  unfold eta2
  split_ifs
  · have hm0 : 0 ≤ max (Real.log 2 - |Real.log (2 * t)|) 0 := le_max_right _ _
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hm0)]
    have hm : max (Real.log 2 - |Real.log (2 * t)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * t))]) (Real.log_nonneg (by norm_num))
    have : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  · simp

lemma a2c_eta2_measurable : Measurable eta2 := by
  unfold eta2
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

lemma a2c_integrable (n : ℕ) :
    Integrable (fun v : ℝ => ‖v‖ ^ n * ‖((eta2 v : ℝ) : ℂ)‖) := by
  set g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ => (3 : ℝ)) with hg
  have hgi : Integrable g :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine Integrable.mono' hgi ?_ ?_
  · apply Measurable.aestronglyMeasurable
    have := a2c_eta2_measurable
    fun_prop
  · refine Filter.Eventually.of_forall (fun v => ?_)
    by_cases hv : v ∈ Icc (0 : ℝ) 1
    · have hgv : g v = 3 := by simp only [hg, indicator_of_mem hv]
      rw [hgv]
      have hv' := hv
      simp only [mem_Icc] at hv'
      have h1 : ‖v‖ ^ n ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg hv'.1]
        exact pow_le_one₀ hv'.1 hv'.2
      have h2 : ‖((eta2 v : ℝ) : ℂ)‖ ≤ 3 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact a2c_eta2_abs_le v
      have h3 : 0 ≤ ‖v‖ ^ n := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg ((eta2 v : ℝ) : ℂ)]
    · have hgv : g v = 0 := by simp only [hg, indicator_of_notMem hv]
      rw [hgv, a2c_eta2_eq_zero hv]
      simp

theorem a2_contDiff :
    ContDiff ℝ 2 (fun t : ℝ => (-2 * π * Complex.I * (t : ℂ)) ^ 2 * fhat eta2 t) := by
  have hfe : fhat eta2 = 𝓕 (fun y : ℝ => ((eta2 y : ℝ) : ℂ)) := by
    funext t
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold fhat e
    congr 1
    funext v
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  have hF : ContDiff ℝ 2 (𝓕 (fun y : ℝ => ((eta2 y : ℝ) : ℂ))) := by
    have := Real.contDiff_fourier (N := 2) (f := fun y : ℝ => ((eta2 y : ℝ) : ℂ))
      (fun n _ => a2c_integrable n)
    exact_mod_cast this
  rw [hfe]
  have h1 : ContDiff ℝ 2 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have hpoly : ContDiff ℝ 2 (fun t : ℝ => (-2 * π * Complex.I * (t : ℂ)) ^ 2) :=
    ((contDiff_const (c := (-2 * π * Complex.I : ℂ))).mul h1).pow 2
  exact hpoly.mul hF

end Sol_LL_Decomp119bLeavesA2

open LL_Decomp119bLeavesA2 in
theorem solution :
    ContDiff ℝ 2 (fun t : ℝ => (-2 * π * Complex.I * (t : ℂ)) ^ 2 * fhat eta2 t) := Sol_LL_Decomp119bLeavesA2.a2_contDiff

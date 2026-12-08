-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_uniform_generator_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:48:48.485607+00:00
-- url     : https://prove2.me/submissions/98d8c192-007d-4da7-9906-8d1c7cbc4226

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal ContDiff
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (ε B : ℝ) (hε : 0 ≤ ε)
    (h₀ : ∀ t ≤ B, |g t| ≤ ε)
    (h₂ : ∀ t ≤ B, |deriv (deriv g) t| ≤ ε) :
    ∀ x ≤ B, ∀ y < 0,
      ‖SpectrallyNegativeLevy.generatorIntegrand g x y‖ ≤ 2*ε*min 1 (y^2) := by
  intro x hx y hy
  have hd : ContDiff ℝ 1 (deriv g) := (show ContDiff ℝ (1+1) g from hg).deriv'
  have hgD (z : ℝ) : DifferentiableAt ℝ g z := hg.differentiable (by norm_num) z
  have hdD (z : ℝ) : DifferentiableAt ℝ (deriv g) z := hd.differentiable (by norm_num) z
  rw [Real.norm_eq_abs]
  by_cases hy₁ : -1 < y
  · have hY : y ∈ Ioo (-1 : ℝ) 1 := ⟨hy₁,hy.trans zero_lt_one⟩
    have Hx : x+y < x := by linarith
    have ⟨z,hz,hzD⟩ := exists_deriv_eq_slope g Hx hg.continuous.continuousOn
      (fun z hz => (hgD z).differentiableWithinAt)
    have ⟨u,hu,huD⟩ := exists_deriv_eq_slope (deriv g) hz.2 hd.continuous.continuousOn
      (fun u hu => (hdD u).differentiableWithinAt)
    have H : SpectrallyNegativeLevy.generatorIntegrand g x y =
        y*(deriv g z-deriv g x) := by
      unfold SpectrallyNegativeLevy.generatorIntegrand
      simp only [indicator_of_mem hY,Pi.one_apply,mul_one]
      rw [hzD]
      rw [show x-(x+y) = -y by ring]
      field_simp [hy.ne]
      <;> ring
    have H' : deriv g x-deriv g z = (x-z)*deriv (deriv g) u := by
      rw [huD]
      field_simp [sub_ne_zero.mpr hz.2.ne']
    have Hz : x-z ≤ |y| := by rw [abs_of_neg hy]; linarith [hz.1]
    have Hu : |deriv (deriv g) u| ≤ ε := h₂ u (hu.2.le.trans hx)
    have hD : |deriv g z-deriv g x| ≤ |y| *ε := by
      rw [abs_sub_comm,H',abs_mul,abs_of_nonneg (sub_nonneg.mpr hz.2.le)]
      exact mul_le_mul Hz Hu (abs_nonneg _) (abs_nonneg _)
    have hmin : min (1:ℝ) (y^2)=y^2 :=
      min_eq_right ((sq_lt_one_iff_abs_lt_one y).mpr (abs_lt.mpr hY)).le
    rw [H,abs_mul,hmin]
    have h := mul_le_mul_of_nonneg_left hD (abs_nonneg y)
    rw [← mul_assoc,← pow_two, sq_abs] at h
    nlinarith [mul_nonneg hε (sq_nonneg y)]
  · have hy' : y ≤ -1 := not_lt.mp hy₁
    have hc : y ∉ Ioo (-1 : ℝ) 1 := fun h => hy₁ h.1
    have hsq : 1 ≤ y^2 := by nlinarith
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [indicator_of_notMem hc,mul_zero,sub_zero,min_eq_left hsq,mul_one]
    exact (abs_sub _ _).trans (by linarith [h₀ (x+y) (by linarith),h₀ x hx])

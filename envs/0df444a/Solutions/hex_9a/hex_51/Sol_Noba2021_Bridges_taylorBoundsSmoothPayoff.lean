-- Prove2me | solution 1 for Noba2021.Bridges.taylorBoundsSmoothPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:21:44.78807+00:00
-- url     : https://prove2.me/submissions/7912ae81-282d-4c55-b8b1-065e426cb58a

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (hw : ContDiff ℝ 3 w) (C₂ C₃ : ℝ)
    (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃)
    (hb₂ : ∀ x, |iteratedDeriv 2 w x| ≤ 2*C₂)
    (hb₃ : ∀ x, |iteratedDeriv 3 w x| ≤ 6*C₃) :
    (∀ x z, |w (x+z)-w x-deriv w x*z| ≤ C₂*z^2) ∧
    (∀ x z, |w (x+z)-w x-deriv w x*z-iteratedDeriv 2 w x/2*z^2| ≤ C₃*|z|^3) := by
  have H (x z : ℝ) (h : x ≠ x+z) (n : ℕ) (hn : n ≤ 3) :
      iteratedDerivWithin n w (uIcc x (x+z)) x = iteratedDeriv n w x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
      (hw.of_le (by exact_mod_cast hn)).contDiffAt left_mem_uIcc
  have p₁ (x z : ℝ) (h : x ≠ x+z) :
      taylorWithinEval w 1 (uIcc x (x+z)) x (x+z)=w x+deriv w x*z := by
    rw [show (1:ℕ)=0+1 by rfl,taylorWithinEval_succ,taylor_within_zero_eval,H x z h 1 (by decide)]
    simp [iteratedDeriv_succ]
    ring
  have p₂ (x z : ℝ) (h : x ≠ x+z) :
      taylorWithinEval w 2 (uIcc x (x+z)) x (x+z)=w x+deriv w x*z+iteratedDeriv 2 w x/2*z^2 := by
    rw [show (2:ℕ)=1+1 by rfl,taylorWithinEval_succ,p₁ x z h,H x z h 2 (by decide)]
    norm_num
    ring
  constructor
  · intro x z
    by_cases hz : z=0
    · simp [hz]
    have hn : x ≠ x+z := by intro H; apply hz; linarith
    have hc : ContDiffOn ℝ (↑(1+1:ℕ)) w (uIcc x (x+z)) := (hw.of_le (by norm_num)).contDiffOn
    obtain ⟨y,_,hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) hn hc
    rw [p₁ x z hn] at hy
    have h' : w (x+z)-w x-deriv w x*z=iteratedDeriv 2 w y*z^2/2 := by
      norm_num [show x+z-x=z by ring] at hy
      linarith only [hy]
    rw [h',abs_div,abs_mul,abs_of_nonneg (sq_nonneg z),abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    apply (div_le_iff₀ (by norm_num)).mpr
    nlinarith [mul_le_mul_of_nonneg_right (hb₂ y) (sq_nonneg z)]
  · intro x z
    by_cases hz : z=0
    · simp [hz]
    have hn : x ≠ x+z := by intro H; apply hz; linarith
    have hc : ContDiffOn ℝ (↑(2+1:ℕ)) w (uIcc x (x+z)) := by simpa using hw.contDiffOn
    obtain ⟨y,_,hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) hn hc
    rw [p₂ x z hn] at hy
    have h' : w (x+z)-w x-deriv w x*z-iteratedDeriv 2 w x/2*z^2=
        iteratedDeriv 3 w y*z^3/6 := by
      norm_num [show x+z-x=z by ring] at hy
      linarith only [hy]
    rw [h',abs_div,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤6)]
    apply (div_le_iff₀ (by norm_num)).mpr
    nlinarith [mul_le_mul_of_nonneg_right (hb₃ y) (show 0≤|z|^3 by positivity)]

-- Prove2me | solution 1 for GlobalTheory.MBLow.Cl.FJD.norm_exp_le_corners
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:36:46.544998+00:00
-- url     : https://prove2.me/submissions/b8c91f68-5a02-4a0b-8bb1-e93ca792997c

import Mathlib
set_option autoImplicit false

theorem solution (α c s : ℂ) (hs : ‖s‖ ≤ 2) :
    ‖Complex.exp (α + s * c)‖ ≤ ‖Complex.exp (α + (2 + 2 * Complex.I) * c)‖ + ‖Complex.exp (α + (2 - 2 * Complex.I) * c)‖ +
      ‖Complex.exp (α + (-2 + 2 * Complex.I) * c)‖ + ‖Complex.exp (α + (-2 - 2 * Complex.I) * c)‖ := by
  simp only [Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  have hu : |s.re| ≤ 2 := (Complex.abs_re_le_norm s).trans hs
  have hv : |s.im| ≤ 2 := (Complex.abs_im_le_norm s).trans hs
  rw [abs_le] at hu hv
  norm_num
  set x := c.re
  set y := c.im
  have pos := fun t : ℝ => (Real.exp_pos t).le
  have key : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → Real.exp t₁ ≤ Real.exp t₂ := fun _ _ h => Real.exp_le_exp.mpr h
  have h1 := pos (α.re + (2 * x - 2 * y))
  have h2 := pos (α.re + (2 * x + 2 * y))
  have h3 := pos (α.re + (-(2 * x) - 2 * y))
  have h4 := pos (α.re + (-(2 * x) + 2 * y))
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · have := key (α.re + (s.re * x - s.im * y)) (α.re + (2 * x + 2 * y)) (by nlinarith)
    linarith
  · have := key (α.re + (s.re * x - s.im * y)) (α.re + (2 * x - 2 * y)) (by nlinarith)
    linarith
  · have := key (α.re + (s.re * x - s.im * y)) (α.re + (-(2 * x) + 2 * y)) (by nlinarith)
    linarith
  · have := key (α.re + (s.re * x - s.im * y)) (α.re + (-(2 * x) - 2 * y)) (by nlinarith)
    linarith

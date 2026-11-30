-- Prove2me | solution 1 for polar_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:33:43.600926+00:00
-- url     : https://prove2.me/submissions/b048ab67-a323-4937-8048-bfe0832d3499

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex

theorem solution (r θ : ℝ) (d : ℂ) :
    (exp (θ * I) * d).re * (I * r * exp (θ * I) * d).im
      - (I * r * exp (θ * I) * d).re * (exp (θ * I) * d).im = r * ‖d‖ ^ 2 := by
  have he : (exp (θ * I)).re ^ 2 + (exp (θ * I)).im ^ 2 = 1 := by
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; exact Real.cos_sq_add_sin_sq θ
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (r * (d.re ^ 2 + d.im ^ 2)) * he

-- Prove2me | solution 2 for polar_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:24:10.373174+00:00
-- url     : https://prove2.me/submissions/22ab6ad7-45dc-4469-89c6-121b9b2e785b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex
theorem _root_.solution (r θ : ℝ) (d : ℂ) :
    (exp (θ * I) * d).re * (I * r * exp (θ * I) * d).im
      - (I * r * exp (θ * I) * d).re * (exp (θ * I) * d).im = r * ‖d‖ ^ 2 := by
  set w := exp (θ * I) * d with hw
  have hnorm : ‖w‖ = ‖d‖ := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h1 : I * r * exp (θ * I) * d = I * r * w := by rw [hw]; ring
  rw [h1, ← hnorm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  ring

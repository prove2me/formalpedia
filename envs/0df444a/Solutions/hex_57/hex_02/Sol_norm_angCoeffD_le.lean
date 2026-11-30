-- Prove2me | solution 1 for norm_angCoeffD_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:15.443138+00:00
-- url     : https://prove2.me/submissions/27eb6767-3dbf-470f-b521-523c6491f282

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_de.hex_14.Thm_norm_exp_neg_int_mul_I
public import Theorems.hex_b2.hex_c3.Thm_norm_inv_two_pi_mul_integral_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {g : ℂ → ℂ} {R' M : ℝ}
    (h : ∀ z ∈ closedBall (0 : ℂ) R', ‖fderiv ℝ g z‖ ≤ M) (n : ℤ) {ρ : ℝ} (hρ : |ρ| ≤ R') :
    ‖angCoeffD g n ρ‖ ≤ M := by
  refine norm_inv_two_pi_mul_integral_le fun θ => ?_
  rw [norm_mul, norm_exp_neg_int_mul_I, one_mul]
  refine ((fderiv ℝ g _).le_opNorm _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I, mul_one]
  exact h _ (by simpa [norm_mul, Complex.norm_exp_ofReal_mul_I] using hρ)

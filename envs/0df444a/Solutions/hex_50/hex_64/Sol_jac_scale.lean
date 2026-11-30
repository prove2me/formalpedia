-- Prove2me | solution 1 for jac_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:42.322058+00:00
-- url     : https://prove2.me/submissions/09922975-cbc8-422a-86a5-d8e3820ac677

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_7c.hex_c4.Thm_deriv_scale

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution {s : ℝ} (hs : 0 ≤ s) (r θ : ℝ) :
    jac (fun z => G ((s : ℂ) * z)) r θ = s * jac G (s * r) θ := by
  simp only [jac, deriv_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  push_cast
  ring_nf

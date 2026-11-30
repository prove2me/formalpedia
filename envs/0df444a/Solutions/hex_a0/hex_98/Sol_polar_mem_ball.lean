-- Prove2me | solution 1 for polar_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:33:17.423404+00:00
-- url     : https://prove2.me/submissions/7d911578-e1e0-4c49-bdc2-9b2ab3b935a7

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {R ρ : ℝ} (θ : ℝ) (hρ : |ρ| < R) : (ρ : ℂ) * cexp (θ * I) ∈ ball (0 : ℂ) R := by
  simpa [norm_mul, Complex.norm_exp_ofReal_mul_I] using hρ

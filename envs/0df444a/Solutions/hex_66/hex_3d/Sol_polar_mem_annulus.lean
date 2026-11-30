-- Prove2me | solution 1 for polar_mem_annulus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:38:19.066453+00:00
-- url     : https://prove2.me/submissions/48cf30a3-5e89-4915-8488-5840a2754533

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {a b ρ : ℝ} (θ : ℝ) (hρ : |ρ| ∈ Ioo a b) :
    (ρ : ℂ) * cexp (θ * I) ∈ annulus a b := by
  have : ‖(ρ : ℂ) * cexp (θ * I)‖ = |ρ| := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  simp only [annulus, mem_setOf_eq, this]
  exact hρ

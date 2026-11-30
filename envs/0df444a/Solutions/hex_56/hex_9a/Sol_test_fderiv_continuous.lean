-- Prove2me | solution 1 for test_fderiv_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:12.787509+00:00
-- url     : https://prove2.me/submissions/27dbce29-d47f-4943-b586-0ee0ed1522dd

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution {ψ : ℂ → ℝ} (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    Continuous (fderiv ℝ ψ) :=
  hψ.1.continuous_fderiv (by simp)

-- Prove2me | solution 1 for L2_inner_toLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:53:18.326008+00:00
-- url     : https://prove2.me/submissions/12091828-817a-401f-a97e-8c7482aebdb6

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {μ : Measure ℂ} (g : Lp ℂ 2 μ) {f : ℂ → ℂ} (hf : MemLp f 2 μ) :
    ⟪g, hf.toLp f⟫_ℂ = ∫ x, conj (g x) * f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

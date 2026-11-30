-- Prove2me | solution 1 for inner_fourier_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:16.951076+00:00
-- url     : https://prove2.me/submissions/18a4b635-a142-4012-b9de-96e27e2cb10f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (f g : Lp ℂ 2 (volume : Measure ℂ)) : ⟪f, 𝓕 g⟫_ℂ = ⟪𝓕⁻ f, g⟫_ℂ := by
  have := Lp.inner_fourier_eq (𝓕⁻ f) g
  rwa [FourierInvPair.fourier_fourierInv_eq] at this

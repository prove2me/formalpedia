-- Prove2me | solution 1 for lintegral_enorm_sq_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:29.770976+00:00
-- url     : https://prove2.me/submissions/22608a0a-2e48-4647-9482-4566ccebc7d2

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : MemLp f 2) : ∫⁻ z, ‖f z‖ₑ ^ 2 < ∞ := by
  have := ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).hasFiniteIntegral
  unfold HasFiniteIntegral at this
  convert this using 3 with z
  rw [enorm_pow, enorm_norm]

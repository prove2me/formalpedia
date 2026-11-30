-- Prove2me | solution 1 for inner_e0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:17:53.19397+00:00
-- url     : https://prove2.me/submissions/f4952ea4-9a5a-42a0-9949-f52bc9d2d7a8

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (x : L2N) : ⟪e0, x⟫_ℂ = x 0 := by
  simp [e0, lp.inner_single_left]

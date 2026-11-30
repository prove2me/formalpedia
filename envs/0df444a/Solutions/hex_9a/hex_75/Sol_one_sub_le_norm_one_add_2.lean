-- Prove2me | solution 2 for one_sub_le_norm_one_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:05:23.420189+00:00
-- url     : https://prove2.me/submissions/d67970a0-26f8-441c-bcf9-eba06eda8aa5

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}
theorem _root_.solution {z : ℂ} : 1 - ‖z‖ ≤ ‖1 + z‖ := by
  have := norm_sub_norm_le (1 : ℂ) (-z)
  simpa [sub_neg_eq_add] using this

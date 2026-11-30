-- Prove2me | solution 1 for one_sub_le_norm_one_add
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:57:42.405735+00:00
-- url     : https://prove2.me/submissions/eb8230de-fc0c-4d89-a544-5229dbbdecff

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}

theorem solution {z : ℂ} : 1 - ‖z‖ ≤ ‖1 + z‖ := by
  have := norm_sub_le (1 + z) z
  simp only [add_sub_cancel_right, norm_one] at this
  linarith

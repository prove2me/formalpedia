-- Prove2me | solution 1 for norm_shiftAdj_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:57:18.972862+00:00
-- url     : https://prove2.me/submissions/23b138a2-8d96-4f81-9080-0e25a2a77661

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

theorem solution : ‖shiftAdj‖ ≤ 1 := by
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

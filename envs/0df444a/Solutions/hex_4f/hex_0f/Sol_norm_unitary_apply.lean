-- Prove2me | solution 1 for norm_unitary_apply
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:58:30.139717+00:00
-- url     : https://prove2.me/submissions/d05078db-b54c-4309-ba2b-1c4266937fc0

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem solution {U : L2N →L[ℂ] L2N} (hU : U ∈ unitary (L2N →L[ℂ] L2N)) (x : L2N) :
    ‖U x‖ = ‖x‖ := by
  exact ContinuousLinearMap.norm_map_of_mem_unitary hU x

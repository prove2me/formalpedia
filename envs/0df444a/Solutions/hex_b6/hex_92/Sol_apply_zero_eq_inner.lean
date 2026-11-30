-- Prove2me | solution 1 for apply_zero_eq_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:24:51.468713+00:00
-- url     : https://prove2.me/submissions/1540e322-cb47-4eb1-9d36-b51ed19ed8de

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_84.hex_c1.Thm_inner_e0


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (W : L2N →L[ℂ] L2N) (x : L2N) : W x 0 = ⟪star W e0, x⟫_ℂ := by
  rw [← inner_e0, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

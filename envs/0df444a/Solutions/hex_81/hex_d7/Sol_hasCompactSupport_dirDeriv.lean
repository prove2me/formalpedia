-- Prove2me | solution 1 for hasCompactSupport_dirDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:41:05.639838+00:00
-- url     : https://prove2.me/submissions/3f8713e5-6b6c-44ba-a71e-4b844284e5f3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}
theorem _root_.solution (hc : HasCompactSupport h) (v : ℂ) :
    HasCompactSupport (dirDeriv h v) := hc.fderiv_apply (𝕜 := ℝ) v

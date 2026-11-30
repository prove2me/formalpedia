-- Prove2me | solution 1 for continuous_polar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:56:04.261136+00:00
-- url     : https://prove2.me/submissions/58b76c15-6280-4205-bca5-1bd2a8d987f8

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * cexp (p.2 * I) := by
  fun_prop

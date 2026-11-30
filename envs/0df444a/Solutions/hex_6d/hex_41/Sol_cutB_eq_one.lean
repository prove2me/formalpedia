-- Prove2me | solution 1 for cutB_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:53.890179+00:00
-- url     : https://prove2.me/submissions/193c2bdb-3007-4e23-9a8d-1f963730af06

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {t : ℝ} (ht : 0 < t) {z : ℂ} (h : 2 * t ≤ 1 - ‖z‖ ^ 2) : cutB t z = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ ht]; linarith)

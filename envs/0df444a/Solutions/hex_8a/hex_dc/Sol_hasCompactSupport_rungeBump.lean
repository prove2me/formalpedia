-- Prove2me | solution 1 for hasCompactSupport_rungeBump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:34:39.548972+00:00
-- url     : https://prove2.me/submissions/5d6f1ae0-02ce-48f3-b14a-5aa22142df2d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_00.hex_69.Thm_rungeBump_eq_zero

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {ρ1 : ℝ} (hρ1 : 0 < ρ1) : HasCompactSupport (rungeBump ρ1) :=
  HasCompactSupport.intro (isCompact_closedBall 0 ρ1) fun y hy => rungeBump_eq_zero hρ1 (by
    rw [mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le)

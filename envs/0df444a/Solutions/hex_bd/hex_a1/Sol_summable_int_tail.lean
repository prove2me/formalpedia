-- Prove2me | solution 1 for summable_int_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:38:14.465777+00:00
-- url     : https://prove2.me/submissions/ec606984-19bd-4548-acbe-d6ee125eba60

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (N : ℕ) :
    Summable fun m : ℤ => if N < m.natAbs then 1 / (m : ℝ) ^ 2 else 0 := by
  refine (Real.summable_one_div_int_pow.2 one_lt_two).of_nonneg_of_le
    (fun m => by split_ifs <;> positivity) (fun m => ?_)
  split_ifs
  · exact le_rfl
  · positivity

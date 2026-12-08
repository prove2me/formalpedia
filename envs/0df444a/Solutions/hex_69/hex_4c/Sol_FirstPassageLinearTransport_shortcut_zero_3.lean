-- Prove2me | solution 3 for FirstPassageLinearTransport.shortcut_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:38:11.191259+00:00
-- url     : https://prove2.me/submissions/9bf376fb-59a8-4fee-b3f4-46c76990e7b2

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Instances.Nat
import Definitions.hex_9e.hex_97.Def_FirstPassageLinearTransport_Basic
set_option autoImplicit true
open FirstPassageLinearTransport
theorem solution : shortcut 0 = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold shortcut; first | rfl | simp_all | ring | omega | grind | aesop)

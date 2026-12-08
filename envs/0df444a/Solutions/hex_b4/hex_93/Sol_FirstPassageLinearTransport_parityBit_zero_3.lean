-- Prove2me | solution 3 for FirstPassageLinearTransport.parityBit_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:51.8207+00:00
-- url     : https://prove2.me/submissions/c4e59346-bcc9-4aaf-8446-3f1afe10f4a8

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Instances.Nat
import Definitions.hex_9e.hex_97.Def_FirstPassageLinearTransport_Basic
set_option autoImplicit true
open FirstPassageLinearTransport
theorem solution (n : ℕ) : (parityBit n 0 : ℕ) = n % 2 := by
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

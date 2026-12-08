-- Prove2me | solution 3 for FirstPassageLinearTransport.stirlingSeq_eq_factorial_div_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:47.886267+00:00
-- url     : https://prove2.me/submissions/d9f83b9a-b893-44ea-85da-a9b22c890471

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Definitions.hex_db.hex_7d.Def_FirstPassageLinearTransport_EntropyBarrier
import Definitions.hex_91.hex_fa.Def_FirstPassageLinearTransport_SharpEntropyBarrier
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators Real
noncomputable section
theorem solution (n : ℕ) :
    Stirling.stirlingSeq n = (Nat.factorial n : ℝ) / stirlingCore n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold stirlingCore; first | rfl | omega | ring | norm_num | simp_all | grind)

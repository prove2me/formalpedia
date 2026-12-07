-- Prove2me | solution 2 for FirstPassageLinearTransport.stirlingSeq_eq_factorial_div_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:20.604684+00:00
-- url     : https://prove2.me/submissions/274306fd-16c2-4666-beb5-57591a23859e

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

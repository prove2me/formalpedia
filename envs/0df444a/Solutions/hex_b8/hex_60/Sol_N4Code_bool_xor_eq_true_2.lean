-- Prove2me | solution 2 for N4Code.bool_xor_eq_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:14:37.801485+00:00
-- url     : https://prove2.me/submissions/3177522a-4db9-4567-9ba6-dcb4365b00ae

import Definitions.hex_a8.hex_a3.Def_N4Code_Definitions
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Definitions.hex_4e.hex_41.Def_N4Code_Basic
set_option autoImplicit true
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
open N4Code
theorem solution (a b : Bool) : Bool.xor a b = true ↔ a ≠ b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

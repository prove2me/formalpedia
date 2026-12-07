-- Prove2me | solution 2 for N4Code.w_i_eq_card_onesOn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:12.316371+00:00
-- url     : https://prove2.me/submissions/13435077-29b3-4072-b3bd-bf16dd3694e8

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
theorem solution {n : ℕ} (C : Code n) (i : ℕ) (y : Word n) :
    w_i C i y = (onesOn (fiber C i) y).card := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

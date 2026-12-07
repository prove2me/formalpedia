-- Prove2me | solution 2 for N4Code.dRow_eq_hammingDist
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:22.294306+00:00
-- url     : https://prove2.me/submissions/37ab34a6-b5a0-4db1-994c-dc160357f02c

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
theorem solution {n : ℕ} (C : Code n) (j : Fin 4) (y : Word n) :
    dRow C j y = hammingDist (row C j) y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

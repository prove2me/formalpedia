-- Prove2me | solution 2 for OBdd.low_root_eq_low
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:33:48.652353+00:00
-- url     : https://prove2.me/submissions/0bd3c064-78df-450f-950a-21f0c4ae5d2c

import Mathlib.Data.Fintype.Sum
import Init.Data.ToString.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic.Linarith
import Definitions.hex_eb.hex_5b.Def_Bdd_Nary
import Definitions.hex_54.hex_a8.Def_Bdd_DecisionTree
import Definitions.hex_1c.hex_88.Def_Bdd_Basic
set_option autoImplicit true
open Pointer
open Bdd
attribute [local instance_reducible] OBdd Bdd.Ordered
theorem solution {O : OBdd n m} {h : O.1.root = node j} : (O.low h).1.root = O.1.heap[j].low := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

-- Prove2me | solution 2 for Bdd.low_root_eq_low
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:32:26.947944+00:00
-- url     : https://prove2.me/submissions/8dc5ab6e-8c7d-4fea-9580-64a9180eb2a3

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
theorem solution {B : Bdd n m} {h : B.root = node j} : (B.low h).root = B.heap[j].low := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

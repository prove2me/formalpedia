-- Prove2me | solution 2 for Bdd.high_root_eq_high
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:32:45.285713+00:00
-- url     : https://prove2.me/submissions/b711fdd3-3098-4020-909b-e6f23e0470fc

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
theorem solution {B : Bdd n m} {h : B.root = node j} : (B.high h).root = B.heap[j].high := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

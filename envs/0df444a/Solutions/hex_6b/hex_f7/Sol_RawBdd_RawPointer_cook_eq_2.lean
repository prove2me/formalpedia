-- Prove2me | solution 2 for RawBdd.RawPointer.cook_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:53.038294+00:00
-- url     : https://prove2.me/submissions/f5ed7af5-fa24-41fb-8154-dfc4ecd4bdc7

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
open RawBdd
theorem solution {p : RawPointer} {h1 h2 : p.Bounded m} : p.cook h1 = p.cook h2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

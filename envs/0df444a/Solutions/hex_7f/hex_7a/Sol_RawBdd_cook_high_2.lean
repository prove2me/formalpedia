-- Prove2me | solution 2 for RawBdd.cook_high
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:32:53.912607+00:00
-- url     : https://prove2.me/submissions/475babb5-8008-49c0-8aa9-0177bab36d39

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
theorem solution {rn : RawNode n} {h1} {h2} : rn.hi.cook (m := m) h1 = (rn.cook h2).high := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

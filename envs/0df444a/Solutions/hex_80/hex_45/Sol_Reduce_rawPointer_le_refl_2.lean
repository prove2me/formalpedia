-- Prove2me | solution 2 for Reduce.rawPointer_le_refl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:27:01.488477+00:00
-- url     : https://prove2.me/submissions/7ac1be53-ae8c-4ee3-96dd-f4c5f3ccb614

import Definitions.hex_12.hex_83.Def_Bdd_Collect
import Mathlib.Data.Sum.Order
import Definitions.hex_1d.hex_f0.Def_Bdd_Reduce_State
set_option autoImplicit true
attribute [local instance_reducible] OBdd Bdd.Ordered
open Pointer
open Bdd
open RawBdd
open Reduce
theorem solution (a : RawPointer) : a ≤ a := by 
  first | rfl | exact le_rfl | simp

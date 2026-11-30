-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise123.greedyElement_mem_Y
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:17.580967+00:00
-- url     : https://prove2.me/submissions/24ef93f3-f876-4eff-82c3-bfae63449f5a

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_8d.hex_59.Def_Scott1980_Neighborhood_Exercise123
import Theorems.hex_28.hex_40.Thm_Scott1980_Neighborhood_Exercise123_Y_mem
import Theorems.hex_cc.hex_34.Thm_Scott1980_Neighborhood_NeighborhoodSystem_interUpTo_subset


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise123
open NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α) (enum : ℕ → Set α) [DecidablePred V.mem]
variable (henum : ∀ n, V.mem (enum n))
include henum
namespace Scott1980.Neighborhood.Exercise123
theorem _root_.solution (n : ℕ) : (greedyElement V enum henum).mem (Y V enum n) :=
  ⟨Y_mem V enum henum n, n + 1, V.interUpTo_subset (Y V enum) (Nat.lt_succ_self n)⟩
end Scott1980.Neighborhood.Exercise123

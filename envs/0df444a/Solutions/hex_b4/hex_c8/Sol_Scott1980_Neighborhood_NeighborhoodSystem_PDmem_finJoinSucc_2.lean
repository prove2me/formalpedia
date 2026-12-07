-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.PDmem_finJoinSucc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:27:17.381101+00:00
-- url     : https://prove2.me/submissions/4feadf94-3d73-465d-a0f1-8c66b8a60a80

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Mathlib.Tactic
import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
theorem solution {m : ℕ} (xs : Fin (m + 1) → V.Element) {W : Set (Set α)} :
    (V.PDfinJoinSucc xs).mem W ↔ V.PDmemFinJoin xs W := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

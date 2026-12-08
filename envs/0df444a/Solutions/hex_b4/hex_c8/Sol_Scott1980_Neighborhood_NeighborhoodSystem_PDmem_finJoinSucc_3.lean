-- Prove2me | solution 3 for Scott1980.Neighborhood.NeighborhoodSystem.PDmem_finJoinSucc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:08.620483+00:00
-- url     : https://prove2.me/submissions/6ab34d00-882a-47fb-bd2a-8ef1fa8377da

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Mathlib.Tactic
import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
theorem solution {m : ℕ} (xs : Fin (m + 1) → V.Element) {W : Set (Set α)} :
    (V.PDfinJoinSucc xs).mem W ↔ V.PDmemFinJoin xs W := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold V.PDfinJoinSucc; try unfold mem; try unfold V.PDmemFinJoin; first | tauto | simp_all | grind | aesop)

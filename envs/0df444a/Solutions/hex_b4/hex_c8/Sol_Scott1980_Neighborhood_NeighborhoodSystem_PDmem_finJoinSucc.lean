-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.PDmem_finJoinSucc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:31.548803+00:00
-- url     : https://prove2.me/submissions/0228d020-3c44-43c9-8dbb-81e4be70ce3d

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Mathlib.Tactic
import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution {m : ℕ} (xs : Fin (m + 1) → V.Element) {W : Set (Set α)} :
    (V.PDfinJoinSucc xs).mem W ↔ V.PDmemFinJoin xs W := Iff.rfl
end Scott1980.Neighborhood.NeighborhoodSystem

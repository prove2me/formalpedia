-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.dagger_upSet_inter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:45.646052+00:00
-- url     : https://prove2.me/submissions/352466af-302b-4213-a500-bdcad0886e81

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_12.hex_e6.Def_Scott1980_Neighborhood_Exercise120
import Mathlib.Tactic
import Definitions.hex_b1.hex_7a.Def_Scott1980_Neighborhood_Definition79

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution {X Y Z : Set α} (hX : V.mem X) (hY : V.mem Y) (hZ : V.mem Z)
    (hsub : Z ⊆ X ∩ Y) : V.dagger.mem (V.upSet X ∩ V.upSet Y) := by
  rw [V.upSet_inter]
  exact ⟨X ∩ Y, V.inter_mem hX hY hZ hsub, rfl⟩
end Scott1980.Neighborhood.NeighborhoodSystem

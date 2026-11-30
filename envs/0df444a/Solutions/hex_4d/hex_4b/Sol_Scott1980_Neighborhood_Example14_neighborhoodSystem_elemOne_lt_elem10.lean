-- Prove2me | solution 1 for Scott1980.Neighborhood.Example14.neighborhoodSystem.elemOne_lt_elem10
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:00:38.309969+00:00
-- url     : https://prove2.me/submissions/d80930b4-2d34-4193-838c-47d35326e535

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_29.hex_6e.Def_Scott1980_Neighborhood_Example14
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


section
set_option autoImplicit true
namespace Scott1980.Neighborhood.Example14
private theorem leaf10_ne_master : leaf10 ≠ master := by
  intro h
  have hmem : (0 : Token) ∈ leaf10 := by rw [h]; simp [master]
  simp [leaf10] at hmem
private theorem leaf10_ne_right : leaf10 ≠ right := by
  intro h
  have hmem : (2 : Token) ∈ leaf10 := by rw [h]; simp [right]
  simp [leaf10] at hmem
namespace neighborhoodSystem
open NeighborhoodSystem
end neighborhoodSystem
end Scott1980.Neighborhood.Example14
end

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example14
open Scott1980.Neighborhood.Example14.neighborhoodSystem
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Example14.neighborhoodSystem
theorem _root_.solution : elemOne < elem10 := by
  constructor
  · intro X hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · intro h
    rcases h leaf10 (Or.inr (Or.inr rfl)) with h1 | h1
    · exact leaf10_ne_master h1
    · exact leaf10_ne_right h1
end Scott1980.Neighborhood.Example14.neighborhoodSystem

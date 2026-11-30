-- Prove2me | solution 1 for Scott1980.Neighborhood.Example14.neighborhoodSystem.elemZero_lt_elem00
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:27:53.257139+00:00
-- url     : https://prove2.me/submissions/a2079045-98d6-4938-ba7e-acd0200290b3

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_29.hex_6e.Def_Scott1980_Neighborhood_Example14
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


section
set_option autoImplicit true
namespace Scott1980.Neighborhood.Example14
private theorem leaf00_ne_master : leaf00 ≠ master := by
  intro h
  have hmem : (0 : Token) ∈ leaf00 := by rw [h]; simp [master]
  simp [leaf00] at hmem
private theorem leaf00_ne_left : leaf00 ≠ left := by
  intro h
  have hmem : (1 : Token) ∈ leaf00 := by rw [h]; simp [left]
  simp [leaf00] at hmem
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
theorem _root_.solution : elemZero < elem00 := by
  constructor
  · intro X hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · intro h
    rcases h leaf00 (Or.inr (Or.inr rfl)) with h1 | h1
    · exact leaf00_ne_master h1
    · exact leaf00_ne_left h1
end Scott1980.Neighborhood.Example14.neighborhoodSystem

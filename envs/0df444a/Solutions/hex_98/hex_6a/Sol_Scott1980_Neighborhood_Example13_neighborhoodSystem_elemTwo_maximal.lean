-- Prove2me | solution 1 for Scott1980.Neighborhood.Example13.neighborhoodSystem.elemTwo_maximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:55.835356+00:00
-- url     : https://prove2.me/submissions/5331fae3-7959-4419-b748-2975f2e209b9

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ef.hex_f2.Def_Scott1980_Neighborhood_Example13
import Theorems.hex_74.hex_5c.Thm_Scott1980_Neighborhood_Example13_neighborhoodSystem_element_classification
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


section
set_option autoImplicit true
namespace Scott1980.Neighborhood.Example13
private theorem twelve_ne_master : twelve ≠ master := by
  intro h
  have hmem : (0 : Token) ∈ twelve := by
    rw [h]
    simp [master]
  simp [twelve] at hmem
private theorem two_ne_master : two ≠ master := by
  intro h
  have hmem : (0 : Token) ∈ two := by
    rw [h]
    simp [master]
  simp [two] at hmem
private theorem two_ne_twelve : two ≠ twelve := by
  intro h
  have hmem : (1 : Token) ∈ two := by
    rw [h]
    simp [twelve]
  simp [two] at hmem
namespace neighborhoodSystem
open NeighborhoodSystem
end neighborhoodSystem
end Scott1980.Neighborhood.Example13
end

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example13
open Scott1980.Neighborhood.Example13.neighborhoodSystem
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Example13.neighborhoodSystem
theorem _root_.solution (x : neighborhoodSystem.Element) (h : elemTwo ≤ x) : x = elemTwo := by
  rcases element_classification x with rfl | rfl | rfl
  · exfalso
    have : bot.mem twelve := h twelve (Or.inr (Or.inl rfl))
    exact twelve_ne_master this
  · exfalso
    have ht := h two (Or.inr (Or.inr rfl))
    rcases ht with h1 | h2
    · exact absurd h1 two_ne_master
    · exact two_ne_twelve h2
  · rfl
end Scott1980.Neighborhood.Example13.neighborhoodSystem

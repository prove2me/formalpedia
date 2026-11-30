-- Prove2me | solution 1 for Scott1980.Neighborhood.Example14.neighborhoodSystem.elem10_maximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:02.704229+00:00
-- url     : https://prove2.me/submissions/d3de317f-6c2d-49da-b678-cd57ebeb13dc

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_29.hex_6e.Def_Scott1980_Neighborhood_Example14
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


section
set_option autoImplicit true
namespace Scott1980.Neighborhood.Example14
private theorem leaf10_subset_right : leaf10 ⊆ right := by
  intro t ht; fin_cases t <;> simp [leaf10, right] at ht ⊢
namespace neighborhoodSystem
open NeighborhoodSystem
private theorem mem_leaf10_imp (x : neighborhoodSystem.Element) (h : x.mem leaf10) :
    x = elem10 := by
  have hright : x.mem right := x.up_mem h mem_right leaf10_subset_right
  apply Element.ext
  intro X
  constructor
  · intro hx
    rcases (mem_iff X).mp (x.sub hx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      have hi := x.inter_mem hx h
      rw [show (left ∩ leaf10 : Set Token) = ∅ from by ext t; fin_cases t <;> simp [left, leaf10]] at hi
      exact not_mem_empty (x.sub hi)
    · exact Or.inr (Or.inl rfl)
    · exfalso
      have hi := x.inter_mem hx h
      rw [show (leaf00 ∩ leaf10 : Set Token) = ∅ from by ext t; fin_cases t <;> simp [leaf00, leaf10]] at hi
      exact not_mem_empty (x.sub hi)
    · exfalso
      have hi := x.inter_mem hx h
      rw [show (leaf01 ∩ leaf10 : Set Token) = ∅ from by ext t; fin_cases t <;> simp [leaf01, leaf10]] at hi
      exact not_mem_empty (x.sub hi)
    · exact Or.inr (Or.inr rfl)
    · exfalso
      have hi := x.inter_mem hx h
      rw [show (leaf11 ∩ leaf10 : Set Token) = ∅ from by ext t; fin_cases t <;> simp [leaf11, leaf10]] at hi
      exact not_mem_empty (x.sub hi)
  · intro hx
    rcases hx with rfl | rfl | rfl
    · exact x.master_mem
    · exact hright
    · exact h
end neighborhoodSystem
end Scott1980.Neighborhood.Example14
end

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example14
open Scott1980.Neighborhood.Example14.neighborhoodSystem
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Example14.neighborhoodSystem
theorem _root_.solution (x : neighborhoodSystem.Element) (h : elem10 ≤ x) : x = elem10 :=
  mem_leaf10_imp x (h leaf10 (Or.inr (Or.inr rfl)))
end Scott1980.Neighborhood.Example14.neighborhoodSystem

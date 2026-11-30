-- Prove2me | solution 1 for Scott1980.Neighborhood.mem_Xenum_iff_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:45.156692+00:00
-- url     : https://prove2.me/submissions/bc938b15-9241-4fdb-93f4-9e887b21e7da

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
namespace Scott1980.Neighborhood
theorem _root_.solution (gN : ℕ → ℕ) (f : ApproximableMap V₀ V₁) (c : ℕ) :
    f ∈ Xenum P₀ P₁ gN c ↔
      (gN c = 1 → ∀ e ∈ decodeList c, f.rel (P₀.X e.unpair.1) (P₁.X e.unpair.2)) := by
  by_cases h : gN c = 1
  · rw [Xenum_pos P₀ P₁ h, mem_stepFun]
    constructor
    · intro hp _ e he
      exact hp (funPair P₀ P₁ e) (List.mem_map.mpr ⟨e, he, rfl⟩)
    · intro himp p hp
      rw [funListOf, List.mem_map] at hp
      obtain ⟨e, he, rfl⟩ := hp
      exact himp h e he
  · rw [Xenum_neg P₀ P₁ h]
    constructor
    · intro _ hcon; exact absurd hcon h
    · intro _; exact Set.mem_univ f
end Scott1980.Neighborhood

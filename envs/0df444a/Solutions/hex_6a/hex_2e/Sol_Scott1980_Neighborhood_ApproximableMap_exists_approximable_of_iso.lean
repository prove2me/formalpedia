-- Prove2me | solution 1 for Scott1980.Neighborhood.ApproximableMap.exists_approximable_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:59.244132+00:00
-- url     : https://prove2.me/submissions/c7b6aa94-eada-4e18-a069-8f29a60328d0

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Theorems.hex_0b.hex_7c.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_ofIso

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (e : V₀.Element ≃o V₁.Element) :
    ∃ f : ApproximableMap V₀ V₁, ∀ x, f.toElementMap x = e x :=
  ⟨ofIso e, toElementMap_ofIso e⟩
end Scott1980.Neighborhood.ApproximableMap

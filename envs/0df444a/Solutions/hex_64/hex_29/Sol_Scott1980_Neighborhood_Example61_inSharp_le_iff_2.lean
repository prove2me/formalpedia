-- Prove2me | solution 2 for Scott1980.Neighborhood.Example61.inSharp_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:07.816155+00:00
-- url     : https://prove2.me/submissions/08e6cce5-7a39-426e-9225-e5923ae48aad

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_0b.hex_41.Def_Scott1980_Neighborhood_Example61

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
open Scott1980.Neighborhood.Example61
variable {α : Type*}
variable (D : NeighborhoodSystem α) (hD : ∀ X, D.mem X → X.Nonempty)
include hD
namespace Scott1980.Neighborhood.Example61
theorem _root_.solution {x x' : D.Element} : inSharp D hD x ≤ inSharp D hD x' ↔ x ≤ x' := by
  constructor
  · intro h X hX
    rcases h (embZero X) (Or.inr ⟨X, hX, rfl⟩) with h0 | ⟨X', hX', heq⟩
    · exact absurd h0 (embZero_ne_Gamma D hD X)
    · rw [← embZero_injective heq] at hX'; exact hX'
  · intro h W hW
    rcases hW with rfl | ⟨X, hX, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨X, h _ hX, rfl⟩
end Scott1980.Neighborhood.Example61

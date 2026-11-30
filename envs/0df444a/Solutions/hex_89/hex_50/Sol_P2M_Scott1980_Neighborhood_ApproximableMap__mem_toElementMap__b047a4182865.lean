-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:35:00.723303+00:00
-- url     : https://prove2.me/submissions/4da77d04-fcfd-4f0b-bc0f-2cb03561ff22

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ : Type*}
open Scott1980.Neighborhood.ApproximableMap₂
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood.ApproximableMap₂
theorem _root_.solution (f : ApproximableMap₂ V₀ V₁ V₂) (x : V₀.Element) (y : V₁.Element)
    {Z : Set γ} : (f.toElementMap₂ x y).mem Z ↔ ∃ X Y, x.mem X ∧ y.mem Y ∧ f.rel X Y Z := Iff.rfl
end Scott1980.Neighborhood.ApproximableMap₂

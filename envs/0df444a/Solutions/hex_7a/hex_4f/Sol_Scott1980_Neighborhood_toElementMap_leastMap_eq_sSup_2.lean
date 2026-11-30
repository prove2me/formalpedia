-- Prove2me | solution 2 for Scott1980.Neighborhood.toElementMap_leastMap_eq_sSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:30:16.206131+00:00
-- url     : https://prove2.me/submissions/e72db0e4-c69f-4e84-9dea-1b9c8f1f740b

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_24.hex_e0.Def_Scott1980_Neighborhood_Exercise328
import Theorems.hex_e8.hex_95.Thm_Scott1980_Neighborhood_leastMap_toElementMap_le_of_ub
import Theorems.hex_c6.hex_bf.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_sSup
import Theorems.hex_5d.hex_08.Thm_Scott1980_Neighborhood_NeighborhoodSystem_sSup_le


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution (L : List (Set α × Set β))
    (hL : ∀ p ∈ L, V₀.mem p.1 ∧ V₁.mem p.2)
    (hcons : ∀ {X}, V₀.mem X → V₁.mem (interYs V₁.master L X)) (x : V₀.Element) :
    (leastMap L hL hcons).toElementMap x
      = V₁.sSup (leastMapVals L hL x) (leastMapVals_bounded hL hcons x) := by
  apply le_antisymm
  · apply leastMap_toElementMap_le_of_ub hL hcons
    intro w hw
    exact V₁.le_sSup _ (leastMapVals_bounded hL hcons x) hw
  · apply V₁.sSup_le
    rintro w ⟨p, hp, hp1x, rfl⟩
    exact val_le_leastMap_toElementMap hL hcons hp hp1x
end Scott1980.Neighborhood

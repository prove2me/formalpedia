-- Prove2me | solution 2 for Scott1980.Neighborhood.Subsystem.toElementMap_inj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:56.467169+00:00
-- url     : https://prove2.me/submissions/cedb3999-8092-46c9-ab42-09e5f953b763

import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}
open Scott1980.Neighborhood.Subsystem
variable {D E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Subsystem
theorem _root_.solution (h : D ◁ E) (x : D.Element) {Y : Set α} :
    (h.inj.toElementMap x).mem Y ↔ E.mem Y ∧ ∃ X, x.mem X ∧ X ⊆ Y := by
  constructor
  · rintro ⟨X, hX, _, hY, hXY⟩
    exact ⟨hY, X, hX, hXY⟩
  · rintro ⟨hY, X, hX, hXY⟩
    exact ⟨X, hX, x.sub hX, hY, hXY⟩
end Scott1980.Neighborhood.Subsystem

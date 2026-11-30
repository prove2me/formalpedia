-- Prove2me | solution 2 for Scott1980.Neighborhood.toUnit_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:29:30.911997+00:00
-- url     : https://prove2.me/submissions/5b39aeab-ac81-432a-9f60-e73f9260b831

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_3b.hex_c1.Def_Scott1980_Neighborhood_Exercise323

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} (V : NeighborhoodSystem α)
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood
theorem _root_.solution (f : ApproximableMap V unitSys) : f = toUnit V := Subsingleton.elim _ _
end Scott1980.Neighborhood

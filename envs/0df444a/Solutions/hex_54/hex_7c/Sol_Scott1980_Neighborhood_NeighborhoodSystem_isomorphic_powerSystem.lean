-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.isomorphic_powerSystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:18:03.223957+00:00
-- url     : https://prove2.me/submissions/2457b630-9e8a-444c-a31d-c7d0a10607be

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_12.hex_e6.Def_Scott1980_Neighborhood_Exercise120

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution : V ≅ᴰ V.powerSystem := ⟨V.powerIso⟩
end Scott1980.Neighborhood.NeighborhoodSystem

-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.isomorphic_tokenSystem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:16.504054+00:00
-- url     : https://prove2.me/submissions/e8ae9f63-632d-421d-8366-2a6ce731e15a

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_35.hex_fd.Def_Scott1980_Neighborhood_Theorem110

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution : V ≅ᴰ V.tokenSystem := ⟨V.tokenIso⟩
end Scott1980.Neighborhood.NeighborhoodSystem

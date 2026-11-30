-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.tokenSystem_toToken_bijective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:41.753351+00:00
-- url     : https://prove2.me/submissions/4aa2a45e-a4ce-4173-a196-a488bfa9c375

import Definitions.hex_35.hex_fd.Def_Scott1980_Neighborhood_Theorem110
import Definitions.hex_23.hex_91.Def_Scott1980_Neighborhood_Exercise121

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution : Function.Bijective V.toToken :=
  V.tokenIso.bijective
end Scott1980.Neighborhood.NeighborhoodSystem

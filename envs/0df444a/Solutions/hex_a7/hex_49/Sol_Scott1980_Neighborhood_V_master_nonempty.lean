-- Prove2me | solution 1 for Scott1980.Neighborhood.V_master_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:19:37.877945+00:00
-- url     : https://prove2.me/submissions/6f99a3de-d3a3-4b0f-9e5b-ba0f7d3a32b8

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_e3.hex_8a.Def_Scott1980_Neighborhood_Exercise812g1b

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution : V.master.Nonempty := Set.univ_nonempty
end Scott1980.Neighborhood

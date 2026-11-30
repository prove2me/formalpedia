-- Prove2me | solution 1 for Scott1980.Neighborhood.Example43.predMap_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:52:29.306761+00:00
-- url     : https://prove2.me/submissions/aa06b504-a6bc-4b1c-bf73-348754d7ab9d

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Theorems.hex_88.hex_f9.Thm_Scott1980_Neighborhood_Example43_constLiftN_bot

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Example43
theorem _root_.solution : predMap.toElementMap N.bot = N.bot :=
  constLiftN_bot N predVal
end Scott1980.Neighborhood.Example43

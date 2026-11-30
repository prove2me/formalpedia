-- Prove2me | solution 1 for Scott1980.Neighborhood.Example43.predMap_natElem_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:02:27.78513+00:00
-- url     : https://prove2.me/submissions/a550cc25-7fbd-4e69-bc46-695967804e32

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Theorems.hex_05.hex_b6.Thm_Scott1980_Neighborhood_Example43_constLiftN_natElem

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Example43
theorem _root_.solution : predMap.toElementMap (natElem 0) = N.bot :=
  constLiftN_natElem N predVal 0
end Scott1980.Neighborhood.Example43

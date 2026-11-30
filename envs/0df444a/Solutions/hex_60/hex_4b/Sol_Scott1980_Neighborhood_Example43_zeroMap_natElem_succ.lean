-- Prove2me | solution 1 for Scott1980.Neighborhood.Example43.zeroMap_natElem_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:02:40.096401+00:00
-- url     : https://prove2.me/submissions/fd802f6b-87a3-4dae-b3ad-a8fbd1818ab0

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Theorems.hex_05.hex_b6.Thm_Scott1980_Neighborhood_Example43_constLiftN_natElem

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Example43
theorem _root_.solution (n : ℕ) : zeroMap.toElementMap (natElem (n + 1)) = Example23.falseElt :=
  constLiftN_natElem T zeroVal (n + 1)
end Scott1980.Neighborhood.Example43

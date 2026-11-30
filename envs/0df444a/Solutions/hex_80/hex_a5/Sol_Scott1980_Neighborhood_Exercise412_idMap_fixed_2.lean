-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise412.idMap_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:02:55.871436+00:00
-- url     : https://prove2.me/submissions/d1962635-ee32-4f7d-a799-f96d543fb8d8

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_65.hex_ab.Def_Scott1980_Neighborhood_Exercise412
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise412
open NeighborhoodSystem ApproximableMap Example12 Example12.neighborhoodSystem
namespace Scott1980.Neighborhood.Exercise412
theorem _root_.solution (x : T.Element) : (idMap T).toElementMap x = x := toElementMap_idMap x
end Scott1980.Neighborhood.Exercise412

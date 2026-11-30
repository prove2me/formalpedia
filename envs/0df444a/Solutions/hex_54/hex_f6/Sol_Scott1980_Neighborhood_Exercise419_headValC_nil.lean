-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise419.headValC_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:25.679319+00:00
-- url     : https://prove2.me/submissions/d5dc72c8-6600-4072-bbea-0163a4a3ff16

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}
namespace Scott1980.Neighborhood.Exercise419
theorem _root_.solution (V : NeighborhoodSystem β) (z a0 a1 : V.Element) :
    headValC V z a0 a1 [] = z := rfl
end Scott1980.Neighborhood.Exercise419

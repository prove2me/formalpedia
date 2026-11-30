-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise419.headValC_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:14.689129+00:00
-- url     : https://prove2.me/submissions/f229b495-a124-401e-9dd0-c2fa996b53b5

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}
namespace Scott1980.Neighborhood.Exercise419
theorem _root_.solution (V : NeighborhoodSystem β) (z a0 a1 : V.Element) (σ : Str) :
    headValC V z a0 a1 (false :: σ) = a0 := rfl
end Scott1980.Neighborhood.Exercise419

-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise511.iterProdIso_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:27:54.088581+00:00
-- url     : https://prove2.me/submissions/9753979d-f824-453b-9e22-8ad980351b9f

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.Exercise511
theorem _root_.solution (z : (iterSys V).Element) :
    iterProdIso V z = pair (component z 0) (ofSeq (fun n => component z (n + 1))) := rfl
end Scott1980.Neighborhood.Exercise511

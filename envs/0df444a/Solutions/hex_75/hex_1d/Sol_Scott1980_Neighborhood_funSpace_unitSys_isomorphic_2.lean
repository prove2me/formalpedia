-- Prove2me | solution 2 for Scott1980.Neighborhood.funSpace_unitSys_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:07:30.532444+00:00
-- url     : https://prove2.me/submissions/85c0d6e8-cfbd-479b-962b-dae8fb999ddc

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_db.hex_27.Def_Scott1980_Neighborhood_Exercise825Unit
import Theorems.hex_25.hex_52.Thm_Scott1980_Neighborhood_isomorphic_of_unique

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution : funSpace unitSys unitSys ≅ᴰ unitSys :=
  isomorphic_of_unique _ _
end Scott1980.Neighborhood

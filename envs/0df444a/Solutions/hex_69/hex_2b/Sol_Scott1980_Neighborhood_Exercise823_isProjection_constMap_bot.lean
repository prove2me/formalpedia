-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise823.isProjection_constMap_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:27:52.303793+00:00
-- url     : https://prove2.me/submissions/0c792e52-7a28-4261-80c1-4ac325d273dd

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Theorems.hex_51.hex_5e.Thm_Scott1980_Neighborhood_Exercise823_isRetraction_constMap_bot
import Theorems.hex_be.hex_5c.Thm_Scott1980_Neighborhood_Exercise823_constMap_bot_le_idMap

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise823
theorem _root_.solution (E : NeighborhoodSystem α) :
    IsProjection (constMap E E.bot) :=
  ⟨isRetraction_constMap_bot E, constMap_bot_le_idMap E⟩
end Scott1980.Neighborhood.Exercise823

-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise419.emptyMap_strBot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:55:50.34973+00:00
-- url     : https://prove2.me/submissions/04e9bdf3-1f5f-43fc-9782-b7549e2ab264

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Theorems.hex_4f.hex_3e.Thm_Scott1980_Neighborhood_Exercise419_liftC_strBot

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}
local notation "𝕥" => Example23.trueElt
local notation "𝕗" => Example23.falseElt
namespace Scott1980.Neighborhood.Exercise419
theorem _root_.solution (σ : Str) :
    emptyMap.toElementMap (strBot σ) = headValC T T.bot 𝕗 𝕗 σ :=
  liftC_strBot T (headValC T T.bot 𝕗 𝕗) (headValC T 𝕥 𝕗 𝕗)
    (headValC_bot_le T T.bot 𝕗 𝕗) (headValC_bot_le T 𝕥 𝕗 𝕗) σ
end Scott1980.Neighborhood.Exercise419

-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise419.zeroMap_strElem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:56:21.97783+00:00
-- url     : https://prove2.me/submissions/1a79746b-ac1f-4d29-9177-4e80d9a44e02

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Theorems.hex_b5.hex_06.Thm_Scott1980_Neighborhood_Exercise419_liftC_strElem

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}
local notation "𝕥" => Example23.trueElt
local notation "𝕗" => Example23.falseElt
namespace Scott1980.Neighborhood.Exercise419
theorem _root_.solution (σ : Str) :
    zeroMap.toElementMap (strElem σ) = headValC T 𝕗 𝕥 𝕗 σ :=
  liftC_strElem T (headValC T T.bot 𝕥 𝕗) (headValC T 𝕗 𝕥 𝕗)
    (headValC_bot_le T T.bot 𝕥 𝕗) (headValC_bot_le T 𝕗 𝕥 𝕗) σ
end Scott1980.Neighborhood.Exercise419

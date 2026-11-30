-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise516.tailMap_consMap_strBot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:06.86486+00:00
-- url     : https://prove2.me/submissions/036c51f6-0df2-4195-861b-bdf7df9a00bd

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Theorems.hex_ef.hex_b5.Thm_Scott1980_Neighborhood_Example44_consMap_strBot


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution (b : Bool) (σ : Str) :
    tailMap.toElementMap ((consMap b).toElementMap (strBot σ)) = strBot σ := by
  rw [consMap_strBot, tailMap_strBot]; rfl
end Scott1980.Neighborhood.Exercise516

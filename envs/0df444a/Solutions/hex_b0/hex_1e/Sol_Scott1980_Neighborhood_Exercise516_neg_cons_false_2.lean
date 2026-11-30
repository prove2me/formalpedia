-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise516.neg_cons_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:12.807234+00:00
-- url     : https://prove2.me/submissions/ad05e11e-b3f2-42b4-992e-eebd3acf4621

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Theorems.hex_cf.hex_78.Thm_Scott1980_Neighborhood_Exercise516_map_ext_C
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_ef.hex_b5.Thm_Scott1980_Neighborhood_Example44_consMap_strBot
import Theorems.hex_95.hex_6c.Thm_Scott1980_Neighborhood_Example44_consMap_strElem


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution : negMap.comp (consMap false) = (consMap true).comp negMap := by
  apply map_ext_C
  · intro σ
    rw [toElementMap_comp, consMap_strBot, negMap_strBot, toElementMap_comp, negMap_strBot,
      consMap_strBot]
    rfl
  · intro σ
    rw [toElementMap_comp, consMap_strElem, negMap_strElem, toElementMap_comp, negMap_strElem,
      consMap_strElem]
    rfl
end Scott1980.Neighborhood.Exercise516

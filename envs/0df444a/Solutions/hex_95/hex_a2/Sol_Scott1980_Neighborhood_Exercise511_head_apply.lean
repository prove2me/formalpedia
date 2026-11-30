-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise511.head_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:33:47.223337+00:00
-- url     : https://prove2.me/submissions/2d4d92ad-17af-4cda-b11a-db4147edef4b

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Theorems.hex_be.hex_4d.Thm_Scott1980_Neighborhood_Exercise511_iterProdIso_apply
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_0b.hex_7c.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_ofIso


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.Exercise511
theorem _root_.solution (z : (iterSys V).Element) :
    (head V).toElementMap z = component z 0 := by
  rw [head, toElementMap_comp, unfold, toElementMap_ofIso, toElementMap_proj₀,
    iterProdIso_apply, fst_pair]
end Scott1980.Neighborhood.Exercise511

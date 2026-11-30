-- Prove2me | solution 2 for Scott1980.Neighborhood.toElementMap_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:28:36.500142+00:00
-- url     : https://prove2.me/submissions/bccab111-e570-488c-b24e-a6fad6878d04

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7b.hex_f9.Def_Scott1980_Neighborhood_Exercise314
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood
theorem _root_.solution (x : V.Element) :
    (diag V).toElementMap x = pair x x := by
  rw [diag, toElementMap_paired, toElementMap_idMap]
end Scott1980.Neighborhood

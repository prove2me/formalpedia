-- Prove2me | solution 1 for Scott1980.Neighborhood.ApproximableMap.inclMap_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:59:54.530134+00:00
-- url     : https://prove2.me/submissions/3a2689fd-92ff-4050-a840-c7959523fbaa

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_a6.hex_d2.Def_Scott1980_Neighborhood_Exercise410
import Definitions.hex_43.hex_28.Def_Scott1980_Neighborhood_Exercise411
import Theorems.hex_54.hex_08.Thm_Scott1980_Neighborhood_ApproximableMap_inclMap_toElementMap
import Theorems.hex_49.hex_a5.Thm_Scott1980_Neighborhood_ApproximableMap_relMap_toElementMap_embed


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (f : ApproximableMap V V) {a : V.Element} (ha : f.toElementMap a = a)
    (g : (relSystem a).Element) :
    (inclMap a).toElementMap ((relMap f ha).toElementMap g) =
      f.toElementMap ((inclMap a).toElementMap g) := by
  rw [inclMap_toElementMap, inclMap_toElementMap, relMap_toElementMap_embed]
end Scott1980.Neighborhood.ApproximableMap

-- Prove2me | solution 2 for Scott1980.Neighborhood.continuousOnMaps_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:46.297983+00:00
-- url     : https://prove2.me/submissions/1c6e51cf-3bb0-4340-bb37-19c6122a3b14

import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
import Theorems.hex_07.hex_4d.Thm_Scott1980_Neighborhood_toStrictMap_toStrictFilter
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u
namespace Scott1980.Neighborhood
theorem _root_.solution : ContinuousOnMaps (idEndofunctor DomainObj) := by
  intro D E
  refine ⟨idMap (strictFun D.sys E.sys), fun f => ?_⟩
  show (toStrictMap ((idMap (strictFun D.sys E.sys)).toElementMap (toStrictFilter f))).1 = f.1
  rw [toElementMap_idMap, toStrictMap_toStrictFilter]
end Scott1980.Neighborhood

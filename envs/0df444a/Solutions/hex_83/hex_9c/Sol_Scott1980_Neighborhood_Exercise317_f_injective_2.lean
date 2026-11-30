-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise317.f_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:30:02.166955+00:00
-- url     : https://prove2.me/submissions/39ebc13c-a1c5-4eda-aee6-c63666f4fc12

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_70.hex_50.Def_Scott1980_Neighborhood_Exercise317
import Theorems.hex_0e.hex_56.Thm_Scott1980_Neighborhood_Exercise317_gf_eq_id
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise317
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap
namespace Scott1980.Neighborhood.Exercise317
theorem _root_.solution : Function.Injective f.toElementMap := by
  intro x y hxy
  have : (g.comp f).toElementMap x = (g.comp f).toElementMap y := by
    rw [toElementMap_comp, toElementMap_comp, hxy]
  rwa [gf_eq_id, toElementMap_idMap, toElementMap_idMap] at this
end Scott1980.Neighborhood.Exercise317

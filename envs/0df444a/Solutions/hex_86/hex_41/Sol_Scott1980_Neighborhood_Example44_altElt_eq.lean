-- Prove2me | solution 1 for Scott1980.Neighborhood.Example44.altElt_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:30:49.715883+00:00
-- url     : https://prove2.me/submissions/2f887fe2-8201-4932-97b1-36a2fe4a77dc

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_6e.hex_51.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_fixElement


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example44
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB
namespace Scott1980.Neighborhood.Example44
theorem _root_.solution : (consMap false).toElementMap ((consMap true).toElementMap altElt) = altElt := by
  have h := toElementMap_fixElement ((consMap false).comp (consMap true))
  rwa [toElementMap_comp] at h
end Scott1980.Neighborhood.Example44

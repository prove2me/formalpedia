-- Prove2me | solution 1 for Scott1980.Neighborhood.isRetraction_idMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:48:27.512294+00:00
-- url     : https://prove2.me/submissions/e2ae50ed-942f-4587-a142-b510821b7e0d

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_74.hex_79.Def_Scott1980_Neighborhood_Definition81
import Theorems.hex_a3.hex_14.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_comp


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution : IsRetraction (idMap E) :=
  idMap_comp (idMap E)
end Scott1980.Neighborhood

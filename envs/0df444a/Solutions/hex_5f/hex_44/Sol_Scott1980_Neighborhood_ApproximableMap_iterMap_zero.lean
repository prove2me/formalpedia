-- Prove2me | solution 1 for Scott1980.Neighborhood.ApproximableMap.iterMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:43:14.672135+00:00
-- url     : https://prove2.me/submissions/f52ec7f5-8bed-4e3b-8c6b-8b5b299d89c0

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (f : ApproximableMap V V) : f.iterMap 0 = idMap V := rfl
end Scott1980.Neighborhood.ApproximableMap

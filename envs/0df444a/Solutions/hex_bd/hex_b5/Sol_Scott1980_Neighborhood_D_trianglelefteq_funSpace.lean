-- Prove2me | solution 1 for Scott1980.Neighborhood.D_trianglelefteq_funSpace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:16:31.266274+00:00
-- url     : https://prove2.me/submissions/f05c705c-d6dd-4ce1-99d3-1e936ef08c12

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_96.hex_6b.Thm_Scott1980_Neighborhood_trianglelefteq_funSpace_const

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} (D : NeighborhoodSystem α)
namespace Scott1980.Neighborhood
theorem _root_.solution : D ⊴ funSpace D D := trianglelefteq_funSpace_const D D
end Scott1980.Neighborhood

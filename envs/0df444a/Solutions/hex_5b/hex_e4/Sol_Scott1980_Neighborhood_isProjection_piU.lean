-- Prove2me | solution 1 for Scott1980.Neighborhood.isProjection_piU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:23:58.024373+00:00
-- url     : https://prove2.me/submissions/ec56527f-3eb4-4230-987d-b21da803ce75

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_c2.hex_77.Thm_Scott1980_Neighborhood_isProjection_piD

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (d : ApproximableMap U U) : IsProjection (piU d) :=
  isProjection_conjArrow (isProjection_piD d)
end Scott1980.Neighborhood

-- Prove2me | solution 1 for Scott1980.Neighborhood.isFinitaryProjection_piD
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:26:38.308231+00:00
-- url     : https://prove2.me/submissions/36fec7ab-01b2-4471-a1af-c168389596ac

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_e3.hex_e2.Thm_Scott1980_Neighborhood_isFinitaryProjection_piD_of_formula
import Theorems.hex_46.hex_25.Thm_Scott1980_Neighborhood_hii_piD

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution (d : ApproximableMap U U) : IsFinitaryProjection (piD d) :=
  isFinitaryProjection_piD_of_formula d (fun x => hii_piD d x)
end Scott1980.Neighborhood

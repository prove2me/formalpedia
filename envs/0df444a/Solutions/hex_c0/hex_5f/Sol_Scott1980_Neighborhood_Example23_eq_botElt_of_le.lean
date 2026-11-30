-- Prove2me | solution 1 for Scott1980.Neighborhood.Example23.eq_botElt_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:23:22.651076+00:00
-- url     : https://prove2.me/submissions/28f30bc6-f16a-4acf-8be2-b9f934b40c5e

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Theorems.hex_eb.hex_c0.Thm_Scott1980_Neighborhood_Example12_neighborhoodSystem_eq_bot_of_le_elemZero_of_le_elemOne


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Example23
theorem _root_.solution {a : T.Element} (h0 : a ≤ trueElt) (h1 : a ≤ falseElt) : a = botElt :=
  Example12.neighborhoodSystem.eq_bot_of_le_elemZero_of_le_elemOne h0 h1
end Scott1980.Neighborhood.Example23

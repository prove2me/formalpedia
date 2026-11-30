-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise724.T_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:07:44.897266+00:00
-- url     : https://prove2.me/submissions/01a53191-2acd-4e41-a0de-27422c69ef97

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)
namespace Scott1980.Neighborhood.Exercise724
theorem _root_.solution : Example23.T.IsEffectivelyGiven := ⟨Tpres⟩
end Scott1980.Neighborhood.Exercise724

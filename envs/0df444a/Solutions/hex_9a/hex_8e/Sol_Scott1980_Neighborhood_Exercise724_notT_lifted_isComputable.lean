-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise724.notT_lifted_isComputable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:03.548186+00:00
-- url     : https://prove2.me/submissions/317d3403-3b3c-49a3-be70-385ae6b0701e

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
import Theorems.hex_0c.hex_68.Thm_Scott1980_Neighborhood_Exercise724_notT_isComputable
import Theorems.hex_65.hex_02.Thm_Scott1980_Neighborhood_Exercise724_postcompose_isComputable

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)
variable {β γ δ : Type*}
namespace Scott1980.Neighborhood.Exercise724
theorem _root_.solution : IsComputableMap LTpres LTpres (postcompose notT) :=
  postcompose_isComputable LTdata LTdata notT_isComputable
end Scott1980.Neighborhood.Exercise724

-- Prove2me | solution 2 for Scott1980.Neighborhood.jArrow_isComputableMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:12:19.210973+00:00
-- url     : https://prove2.me/submissions/396867ef-c348-4005-ab91-f8ca47f0f1d4

import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Theorems.hex_af.hex_25.Thm_Scott1980_Neighborhood_theorem_8_8_b_strong


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
namespace Scott1980.Neighborhood
theorem _root_.solution :
    IsComputableMap UComputablePresentation funSpaceUUPresentation jArrow :=
  (theorem_8_8_b_strong funSpaceUUPresentation).choose_spec.choose_spec.2.2.2
end Scott1980.Neighborhood

-- Prove2me | solution 1 for Scott1980.Neighborhood.jArrow_isComputableMap
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:39:07.465343+00:00
-- url     : https://prove2.me/submissions/bc1bde23-6e23-4228-9b83-a0dd7b339120

import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326

theorem solution :
    IsComputableMap UComputablePresentation funSpaceUUPresentation jArrow := by
  exact (theorem_8_8_b_strong funSpaceUUPresentation).choose_spec.choose_spec.2.2.2

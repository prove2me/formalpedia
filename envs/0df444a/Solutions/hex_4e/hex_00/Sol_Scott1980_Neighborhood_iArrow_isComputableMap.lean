-- Prove2me | solution 1 for Scott1980.Neighborhood.iArrow_isComputableMap
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:39:05.848632+00:00
-- url     : https://prove2.me/submissions/e5f6be56-d4f3-4ddb-8aa9-e6936d1bb574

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
    IsComputableMap funSpaceUUPresentation UComputablePresentation iArrow := by
  exact (theorem_8_8_b_strong funSpaceUUPresentation).choose_spec.choose_spec.2.2.1

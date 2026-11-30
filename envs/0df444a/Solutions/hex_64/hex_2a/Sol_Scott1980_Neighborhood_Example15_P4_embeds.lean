-- Prove2me | solution 1 for Scott1980.Neighborhood.Example15.P4_embeds
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:26:47.411469+00:00
-- url     : https://prove2.me/submissions/717fa8a8-bbd5-4d88-a2fd-67318dd07fcd

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_dd.hex_c2.Def_Scott1980_Neighborhood_PalomarExamples
import Theorems.hex_f0.hex_93.Thm_Scott1980_Neighborhood_U_isUniversal
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example15

theorem solution : neighborhoodSystem ⊴ U := by
  exact U_isUniversal neighborhoodSystem

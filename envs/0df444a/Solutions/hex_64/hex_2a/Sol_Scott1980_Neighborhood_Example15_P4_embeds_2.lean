-- Prove2me | solution 2 for Scott1980.Neighborhood.Example15.P4_embeds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:09:16.886372+00:00
-- url     : https://prove2.me/submissions/7af9eb7e-0c54-427d-824f-7939914d73ad

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_dd.hex_c2.Def_Scott1980_Neighborhood_PalomarExamples
import Theorems.hex_20.hex_ae.Thm_Scott1980_Neighborhood_theorem_8_8


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example15
namespace Scott1980.Neighborhood.Example15
theorem _root_.solution : neighborhoodSystem ⊴ U :=
  theorem_8_8 neighborhoodSystem
end Scott1980.Neighborhood.Example15

-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise422.genOp_nats
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:34:08.403392+00:00
-- url     : https://prove2.me/submissions/398c7373-ff4e-4dd1-afe2-a38e5917f894

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
import Definitions.hex_d2.hex_c6.Def_Scott1980_Neighborhood_Exercise422
import Theorems.hex_37.hex_2d.Thm_Scott1980_Neighborhood_Exercise422_genOp_monotone
import Theorems.hex_2e.hex_38.Thm_Scott1980_Neighborhood_Exercise414_lfpSet_isFixed


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise422
open Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {M : Type*} (zero : M) (succ : M → M)
namespace Scott1980.Neighborhood.Exercise422
theorem _root_.solution : genOp zero succ (nats zero succ) = nats zero succ :=
  lfpSet_isFixed (genOp zero succ) (genOp_monotone zero succ)
end Scott1980.Neighborhood.Exercise422

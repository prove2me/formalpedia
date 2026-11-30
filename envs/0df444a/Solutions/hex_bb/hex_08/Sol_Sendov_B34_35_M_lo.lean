-- Prove2me | solution 1 for Sendov.B34_35.M_lo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:32:57.735185+00:00
-- url     : https://prove2.me/submissions/f2ab3355-13e2-4f33-a6e5-bb754a44dcfc

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_8b.hex_59.Def_Sendov_FiniteRange_Degree34_35

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B34_35
namespace Sendov.B34_35
theorem _root_.solution : M 34 = 33 := by norm_num [M]
end Sendov.B34_35

-- Prove2me | solution 1 for Sendov.B44_45.M_lo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:37:09.224869+00:00
-- url     : https://prove2.me/submissions/56574fbe-28ef-40a8-8584-9a6d3e9f5215

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_35.hex_67.Def_Sendov_FiniteRange_Degree44_45

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B44_45
namespace Sendov.B44_45
theorem _root_.solution : M 44 = 43 := by norm_num [M]
end Sendov.B44_45

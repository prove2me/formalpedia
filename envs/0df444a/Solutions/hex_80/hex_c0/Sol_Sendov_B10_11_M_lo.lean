-- Prove2me | solution 1 for Sendov.B10_11.M_lo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:21:25.337868+00:00
-- url     : https://prove2.me/submissions/ad0a0ca1-a752-4e58-a8f0-bff467ed9908

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_aa.hex_9e.Def_Sendov_FiniteRange_Degree10_11

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B10_11
namespace Sendov.B10_11
theorem _root_.solution : M 10 = 9 := by norm_num [M]
end Sendov.B10_11

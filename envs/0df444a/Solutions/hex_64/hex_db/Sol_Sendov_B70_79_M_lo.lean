-- Prove2me | solution 1 for Sendov.B70_79.M_lo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:50:25.333227+00:00
-- url     : https://prove2.me/submissions/1a0daaa5-b862-48f6-a559-c312a01c21d6

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_ba.hex_a6.Def_Sendov_FiniteRange_Degree70_79

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B70_79
namespace Sendov.B70_79
theorem _root_.solution : M 70 = 69 := by norm_num [M]
end Sendov.B70_79

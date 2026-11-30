-- Prove2me | solution 1 for Sendov.B42_43.M_hi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T18:36:28.266307+00:00
-- url     : https://prove2.me/submissions/a786aebd-6e77-4ec3-9c08-fb565654021f

import Definitions.hex_06.hex_5c.Def_Sendov_FiniteRange_Batch
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
import Definitions.hex_bf.hex_41.Def_Sendov_FiniteRange_Degree42_43

set_option autoImplicit false
set_option linter.style.longLine false
set_option maxRecDepth 4000000
open Sendov
open Sendov.B42_43
namespace Sendov.B42_43
theorem _root_.solution : M 43 = 42 := by norm_num [M]
end Sendov.B42_43

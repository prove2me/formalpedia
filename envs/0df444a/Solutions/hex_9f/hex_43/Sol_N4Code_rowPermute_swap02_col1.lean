-- Prove2me | solution 1 for N4Code.rowPermute_swap02_col1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:41.924449+00:00
-- url     : https://prove2.me/submissions/e3a88e96-1da1-48fb-8d65-76c3727f8ad1

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution : rowPermute swap02 col1 = col1 := by decide
end N4Code

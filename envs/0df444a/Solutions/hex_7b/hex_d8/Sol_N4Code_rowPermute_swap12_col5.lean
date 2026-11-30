-- Prove2me | solution 1 for N4Code.rowPermute_swap12_col5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:27:02.985965+00:00
-- url     : https://prove2.me/submissions/e19bef5f-d74e-4677-8f3a-bed81d2eeaa9

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution : rowPermute swap12 col5 = col3 := by decide
end N4Code

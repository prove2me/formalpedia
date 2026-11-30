-- Prove2me | solution 1 for N4Code.rowPermute_swap12_col3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:28:20.637134+00:00
-- url     : https://prove2.me/submissions/225ff7b8-06b2-42e9-9e7e-a6c544d8b935

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution : rowPermute swap12 col3 = col5 := by decide
end N4Code

-- Prove2me | solution 1 for N4Code.swapVal36_idem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:00:31.2039+00:00
-- url     : https://prove2.me/submissions/1c187ff7-d4d9-43cf-b43c-865465edfefa

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (i : ℕ) : swapVal36 (swapVal36 i) = i := by
  by_cases h3 : i = 3 <;> by_cases h6 : i = 6 <;> simp [swapVal36, h3, h6]
end N4Code

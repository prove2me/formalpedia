-- Prove2me | solution 1 for N4Code.col1_bit3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:07:54.160747+00:00
-- url     : https://prove2.me/submissions/e27ec03f-157b-4bf9-b534-23f25b070442

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : colBit ⟨3, by decide⟩ col1 = true := by decide
end N4Code

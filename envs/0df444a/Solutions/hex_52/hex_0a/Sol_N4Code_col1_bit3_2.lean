-- Prove2me | solution 2 for N4Code.col1_bit3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:11:18.08049+00:00
-- url     : https://prove2.me/submissions/8d4cbdbb-9750-430c-a4a8-61ae24a19d87

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution : colBit ⟨3, by decide⟩ col1 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

-- Prove2me | solution 1 for N4Code.colVal_eq_seven_iff_col7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:20.769959+00:00
-- url     : https://prove2.me/submissions/48bfa32f-3b79-48a9-ba2d-8a0b20623811

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_8c.hex_05.Thm_N4Code_colVal_eq_iff_colOfNat


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (c : Column) : colVal c = 7 ↔ c = col7 := by
  simpa [show colOfNat 7 = col7 by decide] using (colVal_eq_iff_colOfNat c 7 (by norm_num))
end N4Code

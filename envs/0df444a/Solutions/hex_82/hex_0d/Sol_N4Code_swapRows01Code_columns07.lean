-- Prove2me | solution 1 for N4Code.swapRows01Code_columns07
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:36.118144+00:00
-- url     : https://prove2.me/submissions/b979fab4-de68-462c-a093-0b5684c2d1a6

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_70.hex_88.Thm_N4Code_colVal_swapRows01Code
import Theorems.hex_93.hex_98.Thm_N4Code_testBit3_eq_false_of_le7
import Theorems.hex_98.hex_e9.Thm_N4Code_swapVal01_le7
import Theorems.hex_a8.hex_78.Thm_N4Code_Columns07_le7
import Theorems.hex_15.hex_cf.Thm_N4Code_colBit_eq_testBit


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) :
    Columns07 (swapRows01Code C) := by
  intro u
  change colBit ⟨0, by decide⟩ (swapRows01Code C u) = false
  rw [colBit_eq_testBit]
  norm_num
  rw [colVal_swapRows01Code C h07 u]
  exact testBit3_eq_false_of_le7 (swapVal01 (colVal (C u)))
    (swapVal01_le7 (colVal (C u)) (Columns07_le7 C h07 u))
end N4Code

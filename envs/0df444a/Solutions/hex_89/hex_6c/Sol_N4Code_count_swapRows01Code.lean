-- Prove2me | solution 1 for N4Code.count_swapRows01Code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:27.042025+00:00
-- url     : https://prove2.me/submissions/e7fd5330-9069-4d8d-a601-1dd5f47c4a9b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_60.hex_ca.Thm_N4Code_swapVal01_idem
import Theorems.hex_70.hex_88.Thm_N4Code_colVal_swapRows01Code
import Theorems.hex_b1.hex_74.Thm_N4Code_count_involution_map


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (i : ℕ) :
    count (swapRows01Code C) i = count C (swapVal01 i) := by
  exact count_involution_map C (swapRows01Code C) swapVal01
    (colVal_swapRows01Code C h07) swapVal01_idem i
end N4Code

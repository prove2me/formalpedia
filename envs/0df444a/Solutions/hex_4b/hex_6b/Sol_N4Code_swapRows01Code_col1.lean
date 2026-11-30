-- Prove2me | solution 1 for N4Code.swapRows01Code_col1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:27.514582+00:00
-- url     : https://prove2.me/submissions/ccc1e8a9-1ede-487a-98db-04f9284962a8

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_70.hex_88.Thm_N4Code_colVal_swapRows01Code
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (t : Fin n)
    (hcol : C t = col1) : swapRows01Code C t = col1 := by
  have h1 : colVal (C t) = 1 := by rw [hcol]; decide
  have hcv : colVal (swapRows01Code C t) = 1 := by
    rw [colVal_swapRows01Code C h07 t, h1]
    decide
  exact (colVal_eq_one_iff_col1 (swapRows01Code C t)).1 hcv
end N4Code

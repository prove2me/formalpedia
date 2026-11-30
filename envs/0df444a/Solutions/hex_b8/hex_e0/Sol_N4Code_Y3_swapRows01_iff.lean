-- Prove2me | solution 1 for N4Code.Y3_swapRows01_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:41.201658+00:00
-- url     : https://prove2.me/submissions/345e7d02-2045-42e7-8a63-019efd0ce8ae

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_a8.hex_f5.Thm_N4Code_dP_swapRows01
import Theorems.hex_1b.hex_f0.Thm_N4Code_dO_swapRows01
import Theorems.hex_c7.hex_5a.Thm_N4Code_dPp_swapRows01
import Theorems.hex_61.hex_db.Thm_N4Code_dOp_swapRows01

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (t : Fin n) (hcol : C t = col1) (y : Word n) :
    Y3 C t y ↔ Y3 (swapRows01Code C) t (wordFlip01 C y) := by
  unfold Y3
  rw [dPp_swapRows01 C h07 t hcol y, dOp_swapRows01 C h07 t hcol y,
    dP_swapRows01 C h07 y, dO_swapRows01 C h07 y]
end N4Code

-- Prove2me | solution 1 for N4Code.dP_swapRows01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:46.70565+00:00
-- url     : https://prove2.me/submissions/1c21c869-15a6-4852-91ab-e32335270eec

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_35.hex_bc.Thm_N4Code_swap01_apply2
import Theorems.hex_ac.hex_ae.Thm_N4Code_dRow_swapRows01

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (y : Word n) :
    dP (swapRows01Code C) (wordFlip01 C y) = dP C y := by
  unfold dP
  change dRow (swapRows01Code C) 2 (wordFlip01 C y) = dRow C 2 y
  rw [dRow_swapRows01 C h07 2 y, swap01_apply2]
end N4Code

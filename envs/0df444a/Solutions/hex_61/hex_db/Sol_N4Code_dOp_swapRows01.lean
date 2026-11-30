-- Prove2me | solution 1 for N4Code.dOp_swapRows01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:03.735805+00:00
-- url     : https://prove2.me/submissions/d77daba8-261f-4fe7-bfc1-8330972812fd

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_b4.hex_5b.Thm_N4Code_swap01_apply0
import Theorems.hex_cf.hex_1a.Thm_N4Code_swap01_apply1
import Theorems.hex_d0.hex_10.Thm_N4Code_swap01_apply3
import Theorems.hex_b7.hex_83.Thm_N4Code_wordFlip01_flipBit
import Theorems.hex_ac.hex_ae.Thm_N4Code_dRow_swapRows01

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C) (t : Fin n) (hcol : C t = col1) (y : Word n) :
    dOp (swapRows01Code C) t (wordFlip01 C y) = dOp C t y := by
  unfold dOp dO
  rw [← wordFlip01_flipBit C t hcol y]
  change min (dRow (swapRows01Code C) 0 (wordFlip01 C (flipBit t y)))
      (min (dRow (swapRows01Code C) 1 (wordFlip01 C (flipBit t y))) (dRow (swapRows01Code C) 3 (wordFlip01 C (flipBit t y)))) =
    min (dRow C 0 (flipBit t y)) (min (dRow C 1 (flipBit t y)) (dRow C 3 (flipBit t y)))
  rw [dRow_swapRows01 C h07 0 (flipBit t y), dRow_swapRows01 C h07 1 (flipBit t y),
    dRow_swapRows01 C h07 3 (flipBit t y), swap01_apply0, swap01_apply1, swap01_apply3]
  ac_rfl
end N4Code

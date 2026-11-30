-- Prove2me | solution 1 for N4Code.lin_dCode_replace_flip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:54.005801+00:00
-- url     : https://prove2.me/submissions/3e37e7d0-9f56-4065-a0bb-38d7958dec09

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_97.hex_1a.Thm_N4Code_lin_dCode_replace

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col3) :
    dCode (replaceColumn C t col5) (flipBit t y) = min (linOp C t y) (linP C y) := by
  rw [lin_dCode_replace C t (flipBit t y) hcol]
  unfold linOp linPp
  rw [flipBit_involutive]
end N4Code

-- Prove2me | solution 1 for N4Code.linG1_involutive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:32.142411+00:00
-- url     : https://prove2.me/submissions/c8df55af-a340-4154-9f24-85ffcb012652

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_95.hex_08.Thm_N4Code_linY13_complement_closed

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    linG1 C t (linG1 C t y) = y := by
  by_cases hy : linY1 C t y ∨ linY3 C t y
  · have hy' : gY1 (linO C) (linP C) t y ∨ gY3 (linO C) (linP C) t y := hy
    simp [linG1, gG1, hy']
  · have hy' : ¬ (gY1 (linO C) (linP C) t y ∨ gY3 (linO C) (linP C) t y) := by
      simpa [linY1, linY3] using hy
    have hcl := linY13_complement_closed C t y hy
    have hcl' : ¬ (gY1 (linO C) (linP C) t (flipBit t y) ∨
        gY3 (linO C) (linP C) t (flipBit t y)) := by
      simpa [linY1, linY3] using hcl
    simp [linG1, gG1, hy', hcl', flipBit_involutive t y]
end N4Code

-- Prove2me | solution 1 for N4Code.linY13_complement_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:21.000466+00:00
-- url     : https://prove2.me/submissions/c423e5ea-97c5-4cde-a8d3-80b4cdd3b2cc

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_7a.hex_7f.Thm_N4Code_linY13_closed

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    ¬ (linY1 C t y ∨ linY3 C t y) →
      ¬ (linY1 C t (flipBit t y) ∨ linY3 C t (flipBit t y)) := by
  intro hnot h
  exact hnot (linY13_closed C t y h)
end N4Code

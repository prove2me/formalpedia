-- Prove2me | solution 1 for N4Code.linY13_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:45.865261+00:00
-- url     : https://prove2.me/submissions/ccf1e707-0535-413f-9667-8b8c8a6339d5

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    (linY1 C t (flipBit t y) ∨ linY3 C t (flipBit t y)) →
      (linY1 C t y ∨ linY3 C t y) := by
  intro h
  exact gY13_closed (linO C) (linP C) t y
    (linO_flip_bounds C t y).1 (linO_flip_bounds C t y).2
    (linP_flip_bounds C t y).1 (linP_flip_bounds C t y).2 h
end N4Code

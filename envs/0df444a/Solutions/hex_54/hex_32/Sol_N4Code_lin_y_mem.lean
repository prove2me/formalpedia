-- Prove2me | solution 1 for N4Code.lin_y_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:10.512111+00:00
-- url     : https://prove2.me/submissions/60ea2f33-8dcd-4590-90ac-38d73fafadc2

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_c5.hex_ba.Thm_N4Code_gY_mem

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    linY1 C t y ∨ linY2 C t y ∨ linY3 C t y ∨ linY4 C t y ∨ linY5 C t y :=
  gY_mem (linO C) (linP C) t y
    (linO_flip_bounds C t y).1 (linO_flip_bounds C t y).2
    (linP_flip_bounds C t y).1 (linP_flip_bounds C t y).2
end N4Code

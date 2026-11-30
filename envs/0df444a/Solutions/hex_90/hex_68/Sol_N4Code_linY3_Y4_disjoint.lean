-- Prove2me | solution 1 for N4Code.linY3_Y4_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:12.481795+00:00
-- url     : https://prove2.me/submissions/26d13f92-9f89-452b-85f2-7b0126be74bf

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_b2.hex_89.Thm_N4Code_gY3_gY4_disjoint

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    ¬ (linY3 C t y ∧ linY4 C t y) :=
  gY3_gY4_disjoint (linO C) (linP C) t y
end N4Code

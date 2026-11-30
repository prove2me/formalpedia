-- Prove2me | solution 1 for N4Code.linY3_Y5_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:00.737447+00:00
-- url     : https://prove2.me/submissions/c184d05b-3e57-469f-b9c2-d84767cfe6b0

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_f2.hex_1d.Thm_N4Code_gY3_gY5_disjoint

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    ¬ (linY3 C t y ∧ linY5 C t y) :=
  gY3_gY5_disjoint (linO C) (linP C) t y
end N4Code

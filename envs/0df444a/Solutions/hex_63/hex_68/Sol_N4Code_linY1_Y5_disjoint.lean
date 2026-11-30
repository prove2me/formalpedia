-- Prove2me | solution 1 for N4Code.linY1_Y5_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:56.556836+00:00
-- url     : https://prove2.me/submissions/1d228715-fa36-48b8-b625-00b9a1133938

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_d8.hex_5d.Thm_N4Code_gY1_gY5_disjoint

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    ¬ (linY1 C t y ∧ linY5 C t y) :=
  gY1_gY5_disjoint (linO C) (linP C) t y
end N4Code

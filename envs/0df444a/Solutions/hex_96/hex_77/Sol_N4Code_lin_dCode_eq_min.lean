-- Prove2me | solution 1 for N4Code.lin_dCode_eq_min
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:02.785813+00:00
-- url     : https://prove2.me/submissions/dc348667-7a8f-44b4-b6bb-1ced51540978

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (y : Word n) :
    dCode C y = min (linO C y) (linP C y) := by
  unfold dCode linO linP
  ac_rfl
end N4Code

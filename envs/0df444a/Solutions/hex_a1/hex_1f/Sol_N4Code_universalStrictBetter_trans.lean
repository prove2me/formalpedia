-- Prove2me | solution 1 for N4Code.universalStrictBetter_trans
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:06:42.906111+00:00
-- url     : https://prove2.me/submissions/e5bcce21-46e1-445b-9557-d30ae0e1aa71

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {A B C : Code n} (hAB : UniversalStrictBetter A B)
    (hBC : UniversalStrictBetter B C) : UniversalStrictBetter A C := by
  intro ε h0 h1
  exact lt_trans (hBC ε h0 h1) (hAB ε h0 h1)
end N4Code

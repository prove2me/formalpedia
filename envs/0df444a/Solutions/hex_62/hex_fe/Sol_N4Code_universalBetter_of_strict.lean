-- Prove2me | solution 1 for N4Code.universalBetter_of_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:07.116104+00:00
-- url     : https://prove2.me/submissions/d613f5fc-9aa0-4a2d-bd09-2e93561d9202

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
theorem _root_.solution {n : ℕ} {C D : Code n} (h : UniversalStrictBetter C D) :
    UniversalBetter C D := by
  intro ε h0 h1
  exact le_of_lt (h ε h0 h1)
end N4Code

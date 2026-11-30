-- Prove2me | solution 1 for N4Code.universalStrictBetter_of_eq_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:20.225791+00:00
-- url     : https://prove2.me/submissions/169857e7-031e-42d8-b6d9-2a79a40c0b26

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
theorem _root_.solution {n : ℕ} {C D E : Code n} (hCD : UniversalEqual C D)
    (hDE : UniversalStrictBetter D E) : UniversalStrictBetter C E := by
  intro ε h0 h1
  have h1' := hCD ε h0 h1
  have h2' := hDE ε h0 h1
  linarith
end N4Code

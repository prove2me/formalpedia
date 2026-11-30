-- Prove2me | solution 1 for N4Code.universalStrictBetter_of_eq_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:12.744542+00:00
-- url     : https://prove2.me/submissions/0c6b034a-c085-440d-b9d6-0ea0d0bde6a1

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
theorem _root_.solution {n : ℕ} {C D E : Code n} (hDE : UniversalStrictBetter D E)
    (hEC : UniversalEqual E C) : UniversalStrictBetter D C := by
  intro ε h0 h1
  have h1' := hDE ε h0 h1
  have h2' := hEC ε h0 h1
  linarith
end N4Code

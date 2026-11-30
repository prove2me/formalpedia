-- Prove2me | solution 1 for N4Code.cast_code_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:16.044126+00:00
-- url     : https://prove2.me/submissions/211e45c1-d30c-423f-a319-0fc7f0187b3e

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
theorem _root_.solution {m n : ℕ} (h : m = n) (f : Code m) (x : Fin n) :
    (cast (congrArg Code h) f) x = f (Fin.cast h.symm x) := by
  subst h
  simp
end N4Code

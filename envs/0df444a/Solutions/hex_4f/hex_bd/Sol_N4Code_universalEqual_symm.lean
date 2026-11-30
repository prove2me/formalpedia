-- Prove2me | solution 1 for N4Code.universalEqual_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:46.17992+00:00
-- url     : https://prove2.me/submissions/c56f29c0-df5b-4ecf-88d9-9122b5d7cedd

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
theorem _root_.solution {n : ℕ} {C D : Code n} (h : UniversalEqual C D) : UniversalEqual D C := by
  intro ε h0 h1
  exact (h ε h0 h1).symm
end N4Code

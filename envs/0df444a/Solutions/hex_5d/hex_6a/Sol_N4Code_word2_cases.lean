-- Prove2me | solution 1 for N4Code.word2_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:14.462318+00:00
-- url     : https://prove2.me/submissions/ee8c8784-a366-4381-bb06-5821b4711fcc

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution : ∀ y : Word 2, y = w00 ∨ y = w01 ∨ y = w10 ∨ y = w11 := by
  decide
end N4Code

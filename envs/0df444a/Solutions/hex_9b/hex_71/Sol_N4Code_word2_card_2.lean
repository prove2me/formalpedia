-- Prove2me | solution 2 for N4Code.word2_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:16.478511+00:00
-- url     : https://prove2.me/submissions/fde7b548-1add-4f41-b8ce-17a1bfc0a4e1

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
theorem solution : (Finset.univ : Finset (Word 2)).card = 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

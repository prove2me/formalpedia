-- Prove2me | solution 1 for N4Code.word2_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:17:16.572448+00:00
-- url     : https://prove2.me/submissions/d369f95d-31cd-4f9f-b3ff-87bf889dd22b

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
theorem _root_.solution : (Finset.univ : Finset (Word 2)).card = 4 := by
  rw [Finset.card_univ]
  dsimp [Word]
  rw [Fintype.card_fun]
  norm_num
end N4Code

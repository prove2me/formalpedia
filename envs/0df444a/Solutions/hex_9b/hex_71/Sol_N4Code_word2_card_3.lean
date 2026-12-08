-- Prove2me | solution 3 for N4Code.word2_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:18:05.138782+00:00
-- url     : https://prove2.me/submissions/84b0c9e2-6e9c-4bc3-8db8-6950d16eb83d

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Word; try unfold card; first | rfl | omega | ring | norm_num | simp_all | grind)

-- Prove2me | solution 3 for FirstPassageLinearTransport.wordPrefix_boolParityWord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:02.763524+00:00
-- url     : https://prove2.me/submissions/a8c09a83-2edb-4ace-980c-9478c9a13555

import Definitions.hex_53.hex_77.Def_FirstPassageLinearTransport_TimeoutCore
import Definitions.hex_7d.hex_01.Def_FirstPassageLinearTransport_FiniteBallot
import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators
noncomputable section
theorem solution
    {m : ℕ} (x : ℕ) (j : Fin (m + 1)) :
    wordPrefix (boolParityWord m x) j = boolParityWord j x := by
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
  | (try unfold wordPrefix; try unfold boolParityWord; first | rfl | omega | ring | norm_num | simp_all | grind)

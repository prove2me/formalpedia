-- Prove2me | solution 2 for FirstPassageLinearTransport.wordPrefix_boolParityWord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:07.825583+00:00
-- url     : https://prove2.me/submissions/29d5fc29-735d-494c-8006-7924a14c420c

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

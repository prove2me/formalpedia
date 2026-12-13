-- Prove2me | solution 2 for TunnellMap.GloballyRanked.DAState.matchingOfTerminal_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:17.958578+00:00
-- url     : https://prove2.me/submissions/d9aa8ff8-4314-444a-97eb-8077f6fd2a56

import Mathlib
import Definitions.hex_2d.hex_31.Def_TunnellMap_DeferredAcceptanceCorrectness
import Definitions.hex_0c.hex_ed.Def_TunnellMap_DeferredAcceptanceOutput
set_option autoImplicit true
open TunnellMap
open TunnellMap.GloballyRanked
variable {K S T : Type*} [LinearOrder K] [Fintype S] [Fintype T]
  [DecidableEq S] [DecidableEq T]
open TunnellMap.GloballyRanked.DAState
variable (I : GloballyRanked K S T)
theorem solution
    (hcard : Fintype.card S = Fintype.card T)
    (st : I.DAState) (hv : st.Valid I) (hqueue : st.queue = []) (s : S) :
    matchingOfTerminal I hcard st hv hqueue s =
      assignedTarget I st hv hqueue s := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold matchingOfTerminal; try unfold assignedTarget; first | rfl | simp_all | ring | omega | grind | aesop)

-- Prove2me | solution 3 for GlobalTheory.ClosedBallValuationSubring.mem_closedBallSubring
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:10.562323+00:00
-- url     : https://prove2.me/submissions/6cc566fc-e901-437d-973c-7ece4f464a93

import Mathlib
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ClosedBallValuationSubring
variable (K : Type*) [NormedField K] [IsUltrametricDist K]
variable {K}
theorem solution {x : K} : x ∈ closedBallSubring K ↔ ‖x‖ ≤ 1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold closedBallSubring; first | tauto | simp_all | grind | aesop)

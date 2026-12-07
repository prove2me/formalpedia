-- Prove2me | solution 2 for GlobalTheory.ClosedBallValuationSubring.mem_closedBallSubring
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:51:32.415911+00:00
-- url     : https://prove2.me/submissions/8bffc50c-72c5-4640-8013-c4d775f4a3df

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
  exact Iff.rfl

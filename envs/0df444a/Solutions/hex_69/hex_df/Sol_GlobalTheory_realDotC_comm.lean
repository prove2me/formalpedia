-- Prove2me | solution 1 for GlobalTheory.realDotC_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:29:52.022061+00:00
-- url     : https://prove2.me/submissions/26b40373-741b-4ca2-b6f9-8bff7c71517c

import Mathlib
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnCoordsOfLinearIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
open Matrix
namespace GlobalTheory
theorem _root_.solution {g : ℕ} (u w : Fin g → ℂ) : realDotC u w = realDotC w u := by
  unfold realDotC; refine Finset.sum_congr rfl (fun k _ => ?_); ring
end GlobalTheory

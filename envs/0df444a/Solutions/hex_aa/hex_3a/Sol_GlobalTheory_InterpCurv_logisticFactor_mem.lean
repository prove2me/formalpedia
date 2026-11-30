-- Prove2me | solution 1 for GlobalTheory.InterpCurv.logisticFactor_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:17.938799+00:00
-- url     : https://prove2.me/submissions/f0c16744-11be-4307-81fb-bf3f21c8f3f0

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
namespace GlobalTheory.InterpCurv
theorem _root_.solution (κ L u : ℝ) :
    0 < logisticFactor κ L u ∧ logisticFactor κ L u < 1 := by
  have h := Real.exp_pos (κ * (u - L))
  refine ⟨by unfold logisticFactor; positivity, ?_⟩
  rw [logisticFactor, div_lt_one (by positivity)]
  linarith
end GlobalTheory.InterpCurv

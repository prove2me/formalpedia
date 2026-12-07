-- Prove2me | solution 3 for GlobalTheory.LeviCut.RankTwoProof.pow_succ_apply2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:52:47.181487+00:00
-- url     : https://prove2.me/submissions/7a757794-adde-4237-b9f2-3573df8a8e19

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_30.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoConsecutiveProjectorInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.RankTwoProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
theorem solution (Y : Module.End ℚ W) (k : ℕ) (v : W) : (Y ^ (k + 1)) v = (Y ^ k) (Y v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

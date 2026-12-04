-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.proj_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:20:36.636527+00:00
-- url     : https://prove2.me/submissions/8edbaccf-2106-4d19-8005-7e7065657fc2

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo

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
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution {A : Type} [Ring A] [Algebra ℚ A] (K j : ℕ) (X Y : A) : proj K j (-X) (-Y) = proj K j X Y := by
  unfold proj
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_pow, h.neg_pow]
  · rw [h.neg_pow, h.neg_pow, neg_mul_neg]
end GlobalTheory.LeviCut.GridProof

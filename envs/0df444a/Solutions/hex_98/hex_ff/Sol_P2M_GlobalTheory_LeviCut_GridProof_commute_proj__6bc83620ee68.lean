-- Prove2me | solution 1 for P2M_GlobalTheory_LeviCut_GridProof_commute_proj__6bc83620ee68
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:16.386462+00:00
-- url     : https://prove2.me/submissions/03381cef-3f80-4372-891b-d287ee82d90e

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
theorem _root_.solution {A : Type} [Ring A] [Algebra ℚ A] {f X Y : A} (h : ∀ k : ℕ, Commute f (Y ^ k * X ^ k))
    (K j : ℕ) : Commute f (proj K j X Y) := by
  unfold proj
  exact Commute.sum_right _ _ _ fun k _ => (h k).smul_right _
end GlobalTheory.LeviCut.GridProof

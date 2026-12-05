-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.commute_diag_rootP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:48:00.387258+00:00
-- url     : https://prove2.me/submissions/b50610f0-19eb-47d5-9d55-8affbb7e077c

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_98.hex_ff.Thm_P2M_GlobalTheory_LeviCut_GridProof_commute_proj__6bc83620ee68
import Theorems.hex_e7.hex_9c.Thm_GlobalTheory_LeviCut_GridProof_commute_pair_pow
import Theorems.hex_db.hex_2c.Thm_GlobalTheory_LeviCut_GridProof_diag_comm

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
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution (hD : GlRel N D) (K : ℕ) {c i j : ℕ} (hc : c < N) (hi : i < N) (hj : j < N) :
    Commute (D c c) (rootP D K i j) := by
  unfold rootP
  refine commute_proj' (fun k => commute_pair_pow (diag_comm hD hc hi hj) ?_ k) _ _
  rw [diag_comm hD hc hj hi, neg_sub]
end GlobalTheory.LeviCut.GridProof

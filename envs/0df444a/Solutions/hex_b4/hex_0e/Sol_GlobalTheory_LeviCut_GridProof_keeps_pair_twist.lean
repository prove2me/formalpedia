-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.keeps_pair_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:56:31.973484+00:00
-- url     : https://prove2.me/submissions/9cc48b6b-1239-44af-be13-b4dc6f2de615

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_4f.hex_72.Thm_GlobalTheory_LeviCut_GridProof_proj_neg
import Theorems.hex_a4.hex_f4.Thm_GlobalTheory_LeviCut_GridProof_commute_diag_rootP
import Theorems.hex_6f.hex_5a.Thm_GlobalTheory_LeviCut_GridProof_zero_of_comm
import Theorems.hex_96.hex_e7.Thm_GlobalTheory_LeviCut_GridProof_glRel_twist
import Theorems.hex_fd.hex_f0.Thm_GlobalTheory_LeviCut_GridProof_bdd_twist
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution (hD : GlRel N D) {K : ℕ} (hB : Bdd N (2 * K) D) (h2 : RankTwo) {k j : ℕ}
    (hkj : k + 1 < j) (hj : j < N) : Keeps (PZ N D k) (rootP D K (k + 1) j * rootP D K k j) := by
  rintro x ⟨h0, h1⟩
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [Module.End.mul_apply]
    exact zero_of_comm (commute_diag_rootP hD K hc (by omega) hj)
      (zero_of_comm (commute_diag_rootP hD K hc (by omega) hj) (h0 c hc))
  · have := h2 W N K (fun c d => -D d c) (glRel_twist hD) (bdd_twist hB) j (k + 1) k hj (by omega) (by omega)
      (by omega) (by omega) (by omega) (j - (k + 1) - 1) x
      (by simp [h0 j hj]) (by simp [h0 (k + 1) (by omega)]) (by simp [h0 k (by omega)]) (by simp [h1])
    have e : j - k - 1 = j - (k + 1) - 1 + 1 := by omega
    simp only [proj_neg, LinearMap.neg_apply, neg_eq_zero] at this
    simpa only [Module.End.mul_apply, rootP, e] using this
end GlobalTheory.LeviCut.GridProof

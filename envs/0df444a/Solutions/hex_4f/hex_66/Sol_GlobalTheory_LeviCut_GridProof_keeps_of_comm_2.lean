-- Prove2me | solution 2 for GlobalTheory.LeviCut.GridProof.keeps_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:20:27.899273+00:00
-- url     : https://prove2.me/submissions/b29d6da8-5eda-4b66-9a38-fc788089f883

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_6f.hex_5a.Thm_GlobalTheory_LeviCut_GridProof_zero_of_comm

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
theorem _root_.solution {k : ℕ} {f : Module.End ℚ W} (hc : ∀ c < N, Commute (D c c) f)
    (hk : Commute (D k (k + 1)) f) : Keeps (PZ N D k) f := by
  rintro x ⟨h0, h1⟩
  exact ⟨fun c hc' => zero_of_comm (hc c hc') (h0 c hc'), zero_of_comm hk h1⟩
end GlobalTheory.LeviCut.GridProof

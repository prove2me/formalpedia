-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.keeps_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:29:55.265427+00:00
-- url     : https://prove2.me/submissions/f4f73261-94d6-4c70-9c92-94f970b7eb15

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
theorem solution {k : ℕ} {f : Module.End ℚ W} (hc : ∀ c < N, Commute (D c c) f)
    (hk : Commute (D k (k + 1)) f) : Keeps (PZ N D k) f := by
  rintro x ⟨h0, h1⟩
  exact ⟨fun c hc' => zero_of_comm (hc c hc') (h0 c hc'), zero_of_comm hk h1⟩

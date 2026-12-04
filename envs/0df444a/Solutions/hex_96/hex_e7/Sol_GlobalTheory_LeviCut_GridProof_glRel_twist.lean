-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.glRel_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:52.62148+00:00
-- url     : https://prove2.me/submissions/6a335cdc-692f-4e23-940b-12ff0dd6a633

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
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
theorem _root_.solution (hD : GlRel N D) : GlRel N (fun c d => -D d c) := by
  intro a b c d ha hb hc hd
  have h := hD d c b a hd hc hb ha
  have e : -D b a * -D d c - -D d c * -D b a = -(D d c * D b a - D b a * D d c) := by noncomm_ring
  simp only
  rw [e, h]
  by_cases h1 : b = c <;> by_cases h3 : d = a
  · subst h1; subst h3; simp; abel
  · subst h1; simp [h3, Ne.symm h3]
  · subst h3; simp [h1, Ne.symm h1]
  · simp [h1, h3, Ne.symm h1, Ne.symm h3]
end GlobalTheory.LeviCut.GridProof

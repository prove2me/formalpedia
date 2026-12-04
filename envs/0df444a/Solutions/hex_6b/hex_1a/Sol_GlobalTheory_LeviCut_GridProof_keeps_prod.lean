-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridProof.keeps_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:06:44.069576+00:00
-- url     : https://prove2.me/submissions/54fe59e1-f52e-461b-a392-daaba80c5592

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_65.hex_a7.Thm_GlobalTheory_LeviCut_GridProof_keeps_one
import Theorems.hex_20.hex_07.Thm_GlobalTheory_LeviCut_GridProof_keeps_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution {P : W → Prop} (l : List (Module.End ℚ W)) (h : ∀ f ∈ l, Keeps P f) : Keeps P l.prod := by
  induction l with
  | nil => simpa using keeps_one P
  | cons f l ih =>
    rw [List.prod_cons]
    exact keeps_mul (h f (by simp)) (ih fun g hg => h g (by simp [hg]))
end GlobalTheory.LeviCut.GridProof

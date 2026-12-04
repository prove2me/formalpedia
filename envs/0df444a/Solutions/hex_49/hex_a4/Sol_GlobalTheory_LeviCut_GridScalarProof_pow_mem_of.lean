-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridScalarProof.pow_mem_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:20:58.117523+00:00
-- url     : https://prove2.me/submissions/47711c8f-f58b-4039-848f-f1f8df63ea1d

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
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
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℚ M] {S : Submodule ℚ M} {P : Module.End ℚ M}
    (hP : ∀ U ∈ S, P U ∈ S) (k : ℕ) : ∀ U ∈ S, (P ^ k) U ∈ S := by
  induction k with
  | zero => intro U hU; simpa using hU
  | succ k ih => intro U hU; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hP U hU)
end GlobalTheory.LeviCut.GridScalarProof

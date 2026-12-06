-- Prove2me | solution 2 for GlobalTheory.LeviCut.GridScalarProof.grid_van
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:47:55.167622+00:00
-- url     : https://prove2.me/submissions/f45cabf3-72b7-47f6-bcec-f26432de417a

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_7c.hex_f5.Thm_GlobalTheory_LeviCut_GridScalarProof_rowP_mem
import Theorems.hex_f6.hex_9e.Thm_GlobalTheory_LeviCut_GridScalarProof_van_Ico_of_range
import Theorems.hex_e6.hex_ee.Thm_GlobalTheory_LeviCut_GridScalarProof_gridP_succ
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
theorem _root_.solution {a b K : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} (he : GlRel (a + b) e)
    (hD : Dom (a + b) e lam) {T : Module.End ℚ V} (hT : T ∈ vanSub (a + b) e lam (Finset.range a)) :
    ∀ t i, t ≤ i → i ≤ a → gridP (fun c d => adj (e c d)) K a b t T ∈ vanSub (a + b) e lam (Finset.Ico i a) := by
  intro t
  induction t with
  | zero => intro i _ hi; simpa [gridP] using van_Ico_of_range hD hT hi
  | succ t ih =>
    intro i hti hi
    rw [gridP_succ, Module.End.mul_apply]
    refine rowP_mem he (by omega) (by omega) ?_ K _ (ih i (by omega) hi)
    intro j h1 h2
    simp only [Finset.mem_Ico]
    omega
end GlobalTheory.LeviCut.GridScalarProof

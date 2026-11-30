-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.natAdd_lt_of_mem_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:59:32.439146+00:00
-- url     : https://prove2.me/submissions/26dbebfa-b120-4404-83b4-8f5ec8a2498c

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
import Theorems.hex_9b.hex_82.Thm_GlobalTheory_TorsionForm_StrNConj_mem_join

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.StrNConj
variable {n g : ℕ}
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution (j : Fin g) (J : Finset (Fin g)) (hj : ∀ x ∈ J, j < x) :
    ∀ x ∈ join (∅ : Finset (Fin (n + n))) J, Fin.natAdd (n + n) j < x := by
  intro x hx
  rw [mem_join] at hx
  rcases hx with ⟨s, hs, -⟩ | ⟨l, hl, rfl⟩
  · simp at hs
  · have := hj l hl
    rw [Fin.lt_iff_val_lt_val] at this ⊢
    simp only [Fin.val_natAdd]
    omega
end GlobalTheory.TorsionForm.StrNConj

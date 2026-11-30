-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.sum_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:02:33.303554+00:00
-- url     : https://prove2.me/submissions/edc84694-0b3f-4ad2-95be-2e63a81f3c51

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
import Theorems.hex_e6.hex_3a.Thm_GlobalTheory_TorsionForm_StrNConj_join_injective
import Theorems.hex_ea.hex_65.Thm_GlobalTheory_TorsionForm_StrNConj_join_surjective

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
variable {m g : ℕ}
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution (f : Finset (Fin (m + g)) → ℂ) : ∑ T, f T = ∑ S, ∑ I, f (join S I) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective _ ⟨join_injective, join_surjective⟩ _ _ (fun _ => rfl)).symm
end GlobalTheory.TorsionForm.StrNConj

-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.extMap_fibMat_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:05:33.523829+00:00
-- url     : https://prove2.me/submissions/54b30ffb-2ab7-4804-8f57-8a0088afedc0

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
import Theorems.hex_4e.hex_2f.Thm_GlobalTheory_TorsionForm_StrNConj_sum_join
import Theorems.hex_2d.hex_f2.Thm_GlobalTheory_TorsionForm_StrNConj_genProd_join
import Theorems.hex_f9.hex_ec.Thm_GlobalTheory_TorsionForm_extMap_apply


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
theorem _root_.solution (a : Matrix (Fin g) (Fin g) ℂ) (v : Ext (n + n + g))
    (S : Finset (Fin (n + n))) (I : Finset (Fin g)) :
    extMap (fibMat n a) v (join S I) =
      ∑ J, v (join S J) * genProd (fibMat n a) (join ∅ J) (join ∅ I) := by
  rw [extMap_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [sum_join]
  simp_rw [genProd_join a _ _ S I]
  rw [Finset.sum_eq_single S]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ S) h
end GlobalTheory.TorsionForm.StrNConj

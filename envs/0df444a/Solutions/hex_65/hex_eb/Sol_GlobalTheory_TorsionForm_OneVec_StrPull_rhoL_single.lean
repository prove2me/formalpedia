-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.StrPull.rhoL_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:37:16.33065+00:00
-- url     : https://prove2.me/submissions/7550a81e-5667-4bdd-8d91-e7d32c7ed385

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Theorems.hex_86.hex_c0.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_basePart_join
import Theorems.hex_22.hex_32.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_fibrePart_join
import Theorems.hex_0e.hex_7f.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_join_parts
import Theorems.hex_1f.hex_23.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_join_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.StrPull
namespace GlobalTheory.TorsionForm.OneVec.StrPull
theorem _root_.solution {n g : ℕ} (S' : Finset (Fin (1 + 1))) (I : Finset (Fin g)) :
    rhoL (n := n) S' (Pi.single (join ∅ I) 1) =
      if S' = ∅ then Pi.single (join ∅ I) 1 else 0 := by
  funext U
  change (if basePart U = ∅ then (Pi.single (join ∅ I) 1 : Ext (1 + 1 + g)) (join S' (fibrePart U))
    else 0) = _
  by_cases hS : S' = ∅
  · subst hS
    simp only [if_true, Pi.single_apply]
    by_cases hU : U = join ∅ I
    · subst hU; simp [basePart_join, fibrePart_join]
    · rw [if_neg hU]
      split_ifs with hb hj
      · have hf := (join_inj hj).2
        exact absurd ((join_parts U).symm.trans (by rw [hb, hf])) hU
      · rfl
      · rfl
  · rw [if_neg hS]
    simp only [Pi.single_apply]
    split_ifs with hb hj
    · exact absurd (join_inj hj).1 hS
    · rfl
    · rfl
end GlobalTheory.TorsionForm.OneVec.StrPull

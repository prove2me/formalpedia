-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.Reassemble.sum_lam_pull_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:44:56.037177+00:00
-- url     : https://prove2.me/submissions/a72902b1-2604-42ee-bd05-a99792e966c5

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentity
import Theorems.hex_ac.hex_c2.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_basePart_join
import Theorems.hex_cb.hex_1d.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_fibrePart_join
import Theorems.hex_f9.hex_8b.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_join_parts
import Theorems.hex_1d.hex_92.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_wedge_castAdd_join
import Theorems.hex_06.hex_c4.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_pull_rho
import Theorems.hex_7b.hex_87.Thm_GlobalTheory_TorsionForm_OneVec_Reassemble_lamL_apply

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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.Reassemble
namespace GlobalTheory.TorsionForm.OneVec.Reassemble
theorem _root_.solution : ∀ {n g : ℕ} (a : Fin n → ℂ) (w : Ext (1 + 1 + g)),
    ∑ S : Finset (Fin (1 + 1)), lamL S (pullFullL a (rhoL (n := n) S w)) = w := by
  intro n g a w
  simp only [pull_rho]
  funext U
  rw [Finset.sum_apply]
  have huniv : (Finset.univ : Finset (Finset (Fin (1 + 1)))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [lamL_apply]
  rw [← join_parts U]
  generalize basePart U = B
  generalize fibrePart U = Z
  have hB : B = ∅ ∨ B = {0} ∨ B = {1} ∨ B = {0, 1} := by revert B; decide
  rcases hB with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [wedge_castAdd_join, basePart_join, fibrePart_join, sgn]
end GlobalTheory.TorsionForm.OneVec.Reassemble

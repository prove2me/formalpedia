-- Prove2me | solution 1 for GlobalTheory.TorsionForm.contr_wedge_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:49.477209+00:00
-- url     : https://prove2.me/submissions/1e8fe023-b7c2-42bc-93b9-01058c87cd4e

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Theorems.hex_e6.hex_ea.Thm_GlobalTheory_TorsionForm_sgn_insert_of_notMem_ne
import Theorems.hex_ed.hex_98.Thm_GlobalTheory_TorsionForm_sgn_erase_of_mem_ne
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm
theorem _root_.solution {m : ℕ} {i k : Fin m} (hik : i ≠ k) (w : Ext m) :
    contr i (wedge k w) = -wedge k (contr i w) := by
  funext S
  by_cases hiS : i ∈ S
  · have h1 : i ∈ S.erase k := Finset.mem_erase.2 ⟨hik, hiS⟩
    simp [contr, wedge, hiS, h1]
  · have hkS : k ∈ insert i S ↔ k ∈ S := by simp [Ne.symm hik]
    by_cases hk : k ∈ S
    · have h1 : i ∉ S.erase k := fun h => hiS (Finset.mem_of_mem_erase h)
      have hX : (insert i S).erase k = insert i (S.erase k) := Finset.erase_insert_of_ne hik
      simp only [contr, wedge, Pi.neg_apply, hiS, h1, hk, hkS.2 hk, if_true, if_false, hX,
        sgn_insert_of_notMem_ne k hiS, sgn_erase_of_mem_ne i hk]
      rcases lt_or_gt_of_ne hik with h | h
      · simp [h, not_lt.2 h.le]; ring
      · simp [h, not_lt.2 h.le]; ring
    · have : k ∉ insert i S := fun h => hk (hkS.1 h)
      simp [contr, wedge, hiS, hk, this]
end GlobalTheory.TorsionForm

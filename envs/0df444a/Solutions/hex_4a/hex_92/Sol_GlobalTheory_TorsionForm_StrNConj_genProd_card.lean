-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.genProd_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:01:20.987492+00:00
-- url     : https://prove2.me/submissions/0082cd50-92f5-4288-bc3a-324b8d476104

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
import Theorems.hex_95.hex_08.Thm_GlobalTheory_TorsionForm_StrNConj_genProd_insert
import Theorems.hex_6a.hex_a6.Thm_GlobalTheory_TorsionForm_StrNConj_genProd_empty
import Theorems.hex_e9.hex_ba.Thm_GlobalTheory_TorsionForm_StrNConj_wedge_ne_zero
import Theorems.hex_7c.hex_ed.Thm_GlobalTheory_ExtFunctor_genProd_empty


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
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution {m : ℕ} (φ : Matrix (Fin m) (Fin m) ℂ) (T : Finset (Fin m)) :
    ∀ T' : Finset (Fin m), genProd φ T T' ≠ 0 → T'.card = T.card := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro T' h
    rw [genProd_empty] at h
    by_contra hc
    have : T' ≠ ∅ := by rintro rfl; simp at hc
    exact h (by simp [Pi.single_apply, this])
  | insert i T hi ih =>
    intro T' h
    have hiT : i ∉ T := fun h' => lt_irrefl _ (hi i h')
    rw [genProd_insert φ i T hi, Finset.sum_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    have hw := wedge_ne_zero (right_ne_zero_of_mul hk)
    have h1 := ih _ hw.2
    rw [Finset.card_erase_of_mem hw.1] at h1
    have : 0 < T'.card := Finset.card_pos.mpr ⟨k, hw.1⟩
    rw [Finset.card_insert_of_notMem hiT]
    omega
end GlobalTheory.TorsionForm.StrNConj

-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.wedge_contr_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:55.636939+00:00
-- url     : https://prove2.me/submissions/5adcbb99-b6c3-4e60-a810-1d74043ba06b

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Theorems.hex_88.hex_58.Thm_GlobalTheory_TorsionForm_FlatAcyc_sgn_erase_of_lt
import Theorems.hex_58.hex_6e.Thm_GlobalTheory_TorsionForm_FlatAcyc_sgn_erase_of_not_lt
import Theorems.hex_c8.hex_f9.Thm_GlobalTheory_TorsionForm_FlatAcyc_sgn_insert_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {m : ℕ} {i j : Fin m} (hij : i ≠ j) (w : Ext m) :
    wedge i (contr j w) = -contr j (wedge i w) := by
  funext S
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · have : j ∈ S.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
    simp [wedge, contr, hi, hj, this]
  · have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    have hi' : i ∈ insert j S := Finset.mem_insert_of_mem hi
    simp only [wedge, contr, hi, hj, hj', hi', if_true, if_false, Pi.neg_apply]
    rw [Finset.erase_insert_of_ne (Ne.symm hij), sgn_insert_eq hj]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [sgn_erase_of_lt hi h]; simp [not_lt.2 h.le]; ring
    · rw [sgn_erase_of_not_lt (not_lt.2 h.le)]; simp [h]; ring
  · simp [wedge, contr, hi, hj]
  · have : i ∉ insert j S := by simp [hij, hi]
    simp [wedge, contr, hi, hj, this]
end GlobalTheory.TorsionForm.FlatAcyc

-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.wedge_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:22.654155+00:00
-- url     : https://prove2.me/submissions/d8cae7e4-0f4c-43dc-87c1-8cd1395b7536

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Theorems.hex_6b.hex_a0.Thm_GlobalTheory_TorsionForm_FlatAcyc_sgn_mul_erase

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
theorem _root_.solution {m : ℕ} (i j : Fin m) (w : Ext m) :
    wedge i (wedge j w) = -wedge j (wedge i w) := by
  funext S
  by_cases hij : i = j
  · subst hij; simp [wedge]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · have hj' : j ∈ S.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
    have hi' : i ∈ S.erase j := Finset.mem_erase.2 ⟨hij, hi⟩
    simp only [wedge, hi, hj, hj', hi', if_true, Pi.neg_apply]
    rw [Finset.erase_right_comm, ← mul_assoc, ← mul_assoc, sgn_mul_erase hi hj hij]; ring
  · have : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    simp [wedge, hi, hj, this]
  · have : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    simp [wedge, hi, hj, this]
  · simp [wedge, hi, hj]
end GlobalTheory.TorsionForm.FlatAcyc

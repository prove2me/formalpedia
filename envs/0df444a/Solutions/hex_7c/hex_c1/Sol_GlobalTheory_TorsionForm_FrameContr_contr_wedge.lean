-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameContr.contr_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:35:42.639935+00:00
-- url     : https://prove2.me/submissions/9ce981d9-c49c-464f-80a9-019b7b1050ce

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Theorems.hex_bc.hex_a3.Thm_GlobalTheory_TorsionForm_FrameContr_sgn_insert_of_not_lt
import Theorems.hex_db.hex_09.Thm_GlobalTheory_ExtFunctor_sgn_erase_of_lt
import Theorems.hex_c8.hex_63.Thm_GlobalTheory_ExtFunctor_sgn_erase_of_not_lt
import Theorems.hex_4a.hex_d4.Thm_GlobalTheory_ExtFunctor_sgn_insert_of_lt
import Theorems.hex_8d.hex_78.Thm_GlobalTheory_TorsionForm_wedge_contr_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameContr
open GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.TorsionForm.FrameContr
theorem _root_.solution (k i : Fin m) (w : Ext m) :
    contr k (wedge i w) = (if k = i then (1 : ℂ) else 0) • w - wedge i (contr k w) := by
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, one_smul, eq_sub_iff_add_eq, add_comm]; exact wedge_contr_add k w
  rw [if_neg hki, zero_smul, zero_sub]
  funext S
  simp only [contr, wedge, Pi.neg_apply, Finset.mem_insert, Finset.mem_erase]
  by_cases hk : k ∈ S
  · by_cases hi : i ∈ S <;> simp [hk, hi, hki]
  by_cases hi : i ∈ S
  · simp only [hk, hi, if_false, if_true, or_true, and_true, Ne.symm hki, false_and, ne_eq, not_false_eq_true,
      and_false]
    rw [Finset.erase_insert_of_ne hki]
    rcases lt_or_gt_of_ne hki with h | h
    · rw [sgn_insert_of_lt hk h, sgn_erase_of_not_lt (not_lt.2 h.le)]; ring
    · rw [sgn_insert_of_not_lt (not_lt.2 h.le), sgn_erase_of_lt hi h]; ring
  · have hik : i ≠ k := Ne.symm hki
    simp [hk, hi, hki, hik]
end GlobalTheory.TorsionForm.FrameContr

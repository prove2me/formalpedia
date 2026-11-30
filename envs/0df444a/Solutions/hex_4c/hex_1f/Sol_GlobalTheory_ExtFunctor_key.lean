-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:39:13.895235+00:00
-- url     : https://prove2.me/submissions/53519fa4-9e0e-4a94-86e6-bb8970b2114c

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Theorems.hex_72.hex_12.Thm_GlobalTheory_ExtFunctor_wedgeVec_comm
import Theorems.hex_df.hex_2f.Thm_GlobalTheory_ExtFunctor_wedgeVec_self
import Theorems.hex_9d.hex_a3.Thm_GlobalTheory_ExtFunctor_genProd_insert_min
import Theorems.hex_4a.hex_d4.Thm_GlobalTheory_ExtFunctor_sgn_insert_of_lt
import Theorems.hex_f4.hex_c9.Thm_GlobalTheory_ExtFunctor_sgn_of_lt_all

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
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.ExtFunctor
theorem _root_.solution (φ : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Fin m)) : ∀ i,
    (i ∈ S → wedgeVec (φ i) (genProd φ S) = 0) ∧
    (i ∉ S → genProd φ (insert i S) = sgn i S • wedgeVec (φ i) (genProd φ S)) := by
  refine Finset.induction_on_min S ?_ ?_
  · intro i
    refine ⟨by simp, fun _ => ?_⟩
    rw [genProd_insert_min φ (by simp), sgn_of_lt_all (by simp), one_smul]
  · intro a T hmin ih
    have haT : a ∉ T := fun h => lt_irrefl a (hmin a h)
    intro i
    rw [genProd_insert_min φ hmin]
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hiT
      · exact wedgeVec_self _ _
      · rw [wedgeVec_comm, (ih i).1 hiT, map_zero, neg_zero]
    · have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a T)
      have hiT : i ∉ T := fun h => hi (Finset.mem_insert_of_mem h)
      rcases lt_or_gt_of_ne hia with h | h
      · have hall : ∀ x ∈ insert a T, i < x := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact h
          · exact h.trans (hmin x hx)
        rw [genProd_insert_min φ hall, genProd_insert_min φ hmin, sgn_of_lt_all hall, one_smul]
      · have hall : ∀ x ∈ insert i T, a < x := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact h
          · exact hmin x hx
        rw [Finset.insert_comm, genProd_insert_min φ hall, (ih i).2 hiT, map_smul, wedgeVec_comm,
          sgn_insert_of_lt haT h, smul_neg, neg_smul]
end GlobalTheory.ExtFunctor

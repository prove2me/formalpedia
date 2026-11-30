-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.hbd_cone_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:33:00.967179+00:00
-- url     : https://prove2.me/submissions/10be1845-f91f-4c09-b0aa-f28a75705ae7

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
import Theorems.hex_2b.hex_2d.Thm_PositivityTheory_KB_SimplicialChains_hbd_single
import Theorems.hex_e8.hex_e0.Thm_PositivityTheory_KB_SimplicialChains_cone_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {X Y Z : Type}
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution (a : X) (n : ℕ) (c : HC X (n + 1)) :
    hbd X (n + 1) (cone a (n + 1) c) = c - cone a n (hbd X n c) := by
  refine eq_of_single (hbd X (n + 1) ∘ₗ cone a (n + 1)) (LinearMap.id - cone a n ∘ₗ hbd X n)
    (fun t => ?_) c
  simp only [LinearMap.comp_apply, cone_single, hbd_single, LinearMap.id_apply,
    LinearMap.sub_apply, map_sum, map_smul]
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have : (Fin.cons a t : Fin (n + 2) → X) ∘ (Fin.succ j).succAbove
        = (Fin.cons a (t ∘ j.succAbove) : Fin (n + 1) → X) := by
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp
    rw [this, Fin.val_succ, pow_succ]
    simp
end PositivityTheory.KB.SimplicialChains

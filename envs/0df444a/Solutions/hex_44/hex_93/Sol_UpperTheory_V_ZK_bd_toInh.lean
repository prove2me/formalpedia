-- Prove2me | solution 1 for UpperTheory.V.ZK.bd_toInh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:09.774806+00:00
-- url     : https://prove2.me/submissions/0eef542d-3b62-4894-ab79-47e4e0642e71

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Theorems.hex_32.hex_3f.Thm_UpperTheory_V_ZK_hbd_single
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
import Theorems.hex_a5.hex_28.Thm_UpperTheory_V_ZK_ch_ext
import Theorems.hex_98.hex_89.Thm_UpperTheory_V_ZK_toInh_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.ZK.cone_single
attribute [local simp] UpperTheory.V.ZK.hmap_single
attribute [local simp] UpperTheory.V.ZK.toInh_single

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}
variable [Group G]
namespace UpperTheory.V.ZK
theorem _root_.solution (n : ℕ) (y : Ch A G (n + 2)) : bd A G n (toInh A G (n + 1) y) = toInh A G n (hbd A G (n + 1) y) := by
  refine ch_ext A (f := (bd A G n).comp (toInh A G (n + 1))) (g := (toInh A G n).comp (hbd A G (n + 1))) (fun x => ?_) y
  simp only [LinearMap.comp_apply, toInh_single, hbd_single, one_smul, map_sum, map_smul, bd,
    Finsupp.linearCombination_single]
  rw [Fin.sum_univ_succ (n := n + 1)]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.succ_castSucc]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ]
    congr 2
    funext i
    have h1 : ∀ (p : Fin (n + 2)) (q : Fin (n + 1)), (q : ℕ) < p → p.succAbove q = q.castSucc :=
      fun p q h => Fin.succAbove_of_castSucc_lt _ _ h
    have h2 : ∀ (p : Fin (n + 2)) (q : Fin (n + 1)), (p : ℕ) ≤ q → p.succAbove q = q.succ :=
      fun p q h => Fin.succAbove_of_le_castSucc _ _ h
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ h, h1 _ _ (by simp; omega), h1 _ _ (by simp; omega), Fin.succ_castSucc]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ h, h1 _ _ (by simp; omega), h2 _ _ (by simp; omega), Fin.succ_castSucc]
      group
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ h, h2 _ _ (by simp; omega), h2 _ _ (by simp; omega), Fin.succ_castSucc]
end UpperTheory.V.ZK

-- Prove2me | solution 1 for N4Code.equiv_11x_of_counts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:22.964109+00:00
-- url     : https://prove2.me/submissions/89c918aa-99d0-4c9c-8ceb-cb363d50d6e6

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_bb.hex_c4.Thm_N4Code_colVal_unique_of_count_one
import Theorems.hex_fd.hex_ba.Thm_N4Code_colVal_fiber_eq_two
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3) (colX : Column) (i : ℕ)
    (hci : ∀ c : Column, colVal c = i → c = colX)
    (hcolX : colVal colX = i) (hne_i_1 : i ≠ 1)
    (h1 : count C 1 = 2) (hX : count C i = 1)
    (htypes : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = i) :
    Equivalent C (code11x colX) := by
  have h1pos : 1 ≤ count C 1 := by rw [h1]; omega
  have hXpos : 1 ≤ count C i := by rw [hX]
  rcases exists_col_of_colVal C 1 h1pos with ⟨t1a, ht1a⟩
  have hcardf : (Finset.univ.filter fun t : Fin 3 => colVal (C t) = 1).card = 2 := by
    simpa [count_eq_card] using h1
  have ht1a' : t1a ∈ (Finset.univ.filter fun t : Fin 3 => colVal (C t) = 1) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ t1a, ht1a⟩
  have hrest : ((Finset.univ.filter fun t : Fin 3 => colVal (C t) = 1).erase t1a).card = 1 := by
    rw [Finset.card_erase_of_mem ht1a']
    omega
  have hpos : 0 < ((Finset.univ.filter fun t : Fin 3 => colVal (C t) = 1).erase t1a).card := by
    rw [hrest]; norm_num
  rcases Finset.card_pos.mp hpos with ⟨t1b, ht1bm⟩
  have ht1b' : t1b ∈ (Finset.univ.filter fun t : Fin 3 => colVal (C t) = 1) := (Finset.mem_erase.mp ht1bm).2
  have ht1bne : t1b ≠ t1a := (Finset.mem_erase.mp ht1bm).1
  have ht1b : colVal (C t1b) = 1 := (Finset.mem_filter.mp ht1b').2
  rcases exists_col_of_colVal C i hXpos with ⟨tx, htx⟩
  have hc1a : C t1a = col1 := (colVal_eq_one_iff_col1 (C t1a)).mp ht1a
  have hc1b : C t1b = col1 := (colVal_eq_one_iff_col1 (C t1b)).mp ht1b
  have hcx : C tx = colX := hci (C tx) htx
  have huniq1 : ∀ u : Fin 3, colVal (C u) = 1 → u = t1a ∨ u = t1b :=
    colVal_fiber_eq_two (C := C) t1a t1b ht1a ht1b ht1bne.symm h1
  have huniqX : ∀ u : Fin 3, colVal (C u) = i → u = tx :=
    colVal_unique_of_count_one (C := C) tx htx hX
  have hall : ∀ t : Fin 3, C t = col1 ∨ C t = colX := by
    intro t
    rcases htypes t with hv1 | hvi
    · left; exact (colVal_eq_one_iff_col1 (C t)).mp hv1
    · right; exact hci (C t) hvi
  have htri : ∀ t : Fin 3, t = t1a ∨ t = t1b ∨ t = tx := by
    intro t
    rcases hall t with hv1 | hvX
    · have hcv : colVal (C t) = 1 := by rw [hv1]; decide
      rcases huniq1 t hcv with ht1a | ht1b
      · left; exact ht1a
      · right; left; exact ht1b
    · have hcv : colVal (C t) = i := by rw [hvX, hcolX]
      right; right; exact huniqX t hcv
  have htne1a : tx ≠ t1a := by
    intro heq
    have hcv : colVal (C t1a) = i := by rw [← heq]; exact htx
    exact hne_i_1 (hcv.symm.trans ht1a)
  have htne1b : tx ≠ t1b := by
    intro heq
    have hcv : colVal (C t1b) = i := by rw [← heq]; exact htx
    exact hne_i_1 (hcv.symm.trans ht1b)
  let toFun : Fin 3 → Fin 3 := fun t => if t = t1a then ⟨0, by decide⟩ else if t = t1b then ⟨1, by decide⟩ else ⟨2, by decide⟩
  let invFun : Fin 3 → Fin 3 := fun j => if j.val = 0 then t1a else if j.val = 1 then t1b else tx
  let p : Fin 3 ≃ Fin 3 :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro t
        rcases htri t with ht1c | ht2c | htxc
        · subst t; simp [toFun, invFun]
        · subst t; simp [toFun, invFun, ht1bne]
        · subst t; simp [toFun, invFun, htne1a, htne1b]
      right_inv := by
        intro j
        fin_cases j
        · simp [toFun, invFun]
        · simp [toFun, invFun, ht1bne]
        · simp [toFun, invFun, htne1a, htne1b] }
  refine ⟨Equiv.refl (Fin 4), p, fun _ => false, ?_⟩
  intro t
  rcases htri t with ht1c | ht2c | htxc
  · subst t
    have hp : p t1a = ⟨0, by decide⟩ := by simp [p, toFun]
    simp [code11x, hp, hc1a]
    change col1 = col1
    rfl
  · subst t
    have hp : p t1b = ⟨1, by decide⟩ := by simp [p, toFun, ht1bne]
    simp [code11x, hp, hc1b]
    change col1 = col1
    rfl
  · subst t
    have hp : p tx = ⟨2, by decide⟩ := by simp [p, toFun, htne1a, htne1b]
    simp [code11x, hp, hcx]
    change colX = colX
    rfl
end N4Code

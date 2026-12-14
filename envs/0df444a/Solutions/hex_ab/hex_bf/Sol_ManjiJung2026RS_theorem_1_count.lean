-- Prove2me | solution 1 for ManjiJung2026RS.theorem_1_count
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-14T17:57:16.837058+00:00
-- url     : https://prove2.me/submissions/c4dd5f3f-6260-4da9-bf15-9d8fcc42593b

import Theorems.hex_90.hex_36.Thm_ManjiJung2026RS_P_zero
import Theorems.hex_19.hex_83.Thm_ManjiJung2026RS_P_one
import Theorems.hex_b7.hex_f3.Thm_ManjiJung2026RS_P_ne_zero
import Theorems.hex_59.hex_46.Thm_ManjiJung2026RS_lemma_3
import Theorems.hex_e4.hex_b8.Thm_ManjiJung2026RS_count_L_neg_one
import Theorems.hex_f7.hex_c1.Thm_ManjiJung2026RS_root_neg_one_iff
import Theorems.hex_5e.hex_7e.Thm_ManjiJung2026RS_count_neg_one_R
import Theorems.hex_b3.hex_75.Thm_ManjiJung2026RS_count_pos
import Theorems.hex_f9.hex_61.Thm_ManjiJung2026RS_count_total

open Polynomial ManjiJung2026RS Set

namespace RootPartition

lemma add (p : ℝ[X]) (hp : p ≠ 0) {s t : Set ℝ} (hd : Disjoint s t) :
    rootsIn p (s ∪ t) = rootsIn p s + rootsIn p t := by
  have hf := Polynomial.finite_setOfPred_isRoot hp
  have h : {x | x ∈ s ∪ t ∧ p.IsRoot x} =
      {x | x ∈ s ∧ p.IsRoot x} ∪ {x | x ∈ t ∧ p.IsRoot x} := by
    ext x
    simp [or_and_right]
  unfold rootsIn
  rw [h]
  exact ncard_union_eq (disjoint_left.mpr fun _ h₁ h₂ => disjoint_left.mp hd h₁.1 h₂.1)
    (hf.subset fun _ h' => h'.2) (hf.subset fun _ h' => h'.2)

lemma middle (n : ℕ) (hn : 2 ≤ n) : (rootsIn (P n) {-1} : ℤ) = qInt n := by
  classical
  unfold rootsIn qInt
  split_ifs with h
  · have he : {x : ℝ | x ∈ ({-1} : Set ℝ) ∧ (P n).IsRoot x} = {-1} := by
      ext x
      simp only [mem_ofPred_eq, mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl
      exact (root_neg_one_iff n hn).mpr h
    rw [he]
    simp
  · have he : {x : ℝ | x ∈ ({-1} : Set ℝ) ∧ (P n).IsRoot x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_singleton_iff, notMem_empty, iff_false]
      rintro ⟨rfl, hx⟩
      exact h ((root_neg_one_iff n hn).mp hx)
    rw [he]
    simp

lemma split_roots (n : ℕ) (hn : 2 ≤ n) :
    {x | (P n).IsRoot x}.ncard =
      rootsIn (P n) (Ioo L (-1)) + rootsIn (P n) {-1} +
      rootsIn (P n) (Ioo (-1) R) + rootsIn (P n) (Ioi 0) := by
  have hr : R < 0 := by
    unfold R
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have he : {x | (P n).IsRoot x} = {x | x ∈ Ioo L (-1) ∪ {-1} ∪ Ioo (-1) R ∪ Ioi 0 ∧
      (P n).IsRoot x} := by
    ext x
    refine ⟨fun hx => ⟨?_, hx⟩, fun hx => hx.2⟩
    have hu := mt (lemma_3 n (by omega) x) (not_not.mpr hx)
    simp only [mem_union, mem_Ioo, mem_singleton_iff, mem_Ioi]
    grind
  have hd : Disjoint (Ioo L (-1) ∪ {-1} ∪ Ioo (-1) R) (Ioi 0) := by
    simp only [disjoint_left, mem_union, mem_Ioo, mem_singleton_iff, mem_Ioi]
    grind
  have he' : Disjoint (Ioo L (-1) ∪ {-1}) (Ioo (-1) R) := by
    simp only [disjoint_left, mem_union, mem_Ioo, mem_singleton_iff]
    grind
  have hd' : Disjoint (Ioo L (-1)) {-1} := by simp
  rw [he]
  exact (add _ (P_ne_zero n) hd).trans (by rw [add _ (P_ne_zero n) he', add _ (P_ne_zero n) hd'])

end RootPartition

theorem solution (n : ℕ) : Set.ncard {y : ℝ | (P n).IsRoot y} = A n := by
  rcases n with _ | _ | n
  · simp [P_zero, IsRoot.def, A, b]
  · have he : {y : ℝ | (P 1).IsRoot y} = {-1} := by
      ext y
      simp only [P_one, IsRoot.def, eval_add, eval_X, eval_one, mem_ofPred_eq, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [he]
    simp [A, b]
  have hn : 2 ≤ n + 2 := by omega
  rw [RootPartition.split_roots _ hn, count_pos _ hn]
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [count_L_neg_one _ hn, RootPartition.middle _ hn, count_neg_one_R _ hn]
  rw [← count_total _ hn]
  split_ifs <;> norm_num <;> ring

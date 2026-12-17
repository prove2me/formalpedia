-- Prove2me | solution 1 for AdvFaultPCP.claim_3_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:29:07.735231+00:00
-- url     : https://prove2.me/submissions/65c7fed8-a91f-4901-94b4-df43ceb874a4

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_b4.hex_5d.Def_AdvFaultPCP_Closure

set_option autoImplicit false

open AdvFaultPCP

open Classical

namespace C39

variable {u n : ℕ}

lemma line_of_mem (i : Fin u) (j p : Fin u → Fin n) (hp : p ∈ line (n := fun _ => n) i j) :
    line (n := fun _ => n) i p = line (n := fun _ => n) i j := by
  simp only [line, Finset.mem_image, Finset.mem_univ, true_and] at hp
  obtain ⟨a, rfl⟩ := hp
  simp only [line, Function.update_idem]

lemma self_mem_line (i : Fin u) (j : Fin u → Fin n) : j ∈ line (n := fun _ => n) i j := by
  simp only [line, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨j i, Function.update_eq_self i j⟩

lemma lamClosure_closed (lam : ℝ) (X : Finset (Fin u → Fin n)) :
    IsLamClosed lam (lamClosure lam X) := by
  intro i j
  by_cases h : (((lamClosure lam X) ∩ line (n := fun _ => n) i j).card : ℝ) < lam
  · exact Or.inl h
  · right
    intro p hp
    simp only [lamClosure, Finset.mem_filter, Finset.mem_univ, true_and]
    intro S hXS hS
    have hCS : lamClosure lam X ⊆ S := by
      intro q hq
      simp only [lamClosure, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact hq S hXS hS
    rcases hS i j with h' | h'
    · exfalso
      apply h
      have hle : ((lamClosure lam X) ∩ line (n := fun _ => n) i j).card ≤
          (S ∩ line (n := fun _ => n) i j).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right hCS)
      have hle' : (((lamClosure lam X) ∩ line (n := fun _ => n) i j).card : ℝ) ≤
          ((S ∩ line (n := fun _ => n) i j).card : ℝ) := by exact_mod_cast hle
      linarith
    · exact h' hp

lemma subset_lamClosure (lam : ℝ) (X : Finset (Fin u → Fin n)) : X ⊆ lamClosure lam X := by
  intro p hp
  simp only [lamClosure, Finset.mem_filter, Finset.mem_univ, true_and]
  intro S hXS _
  exact hXS hp

lemma main (lam : ℝ) (E Fs : Finset (Fin u → Fin n)) :
    ∀ i, Sset lam Fs E i ⊆ Sset (lam / 2) ∅ E i ∪ lamClosure (lam / 2) (colNbhd Fs) := by
  intro i
  induction i with
  | zero =>
    simp only [Sset]
    exact Finset.subset_union_left
  | succ k ih =>
    by_cases hk : k < u
    · intro j hj
      simp only [Sset, hk, dif_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      set L := line (n := fun _ => n) ⟨k, hk⟩ j with hL
      set C := lamClosure (lam / 2) (colNbhd Fs) with hC
      rcases hj with hcard | hne
      · -- many points of `S_k` on the column: split them between `S'_k` and the closure
        have hsub : Sset lam Fs E k ∩ L ⊆ (Sset (lam / 2) ∅ E k ∩ L) ∪ (C ∩ L) := by
          intro q hq
          rw [Finset.mem_inter] at hq
          rcases Finset.mem_union.mp (ih hq.1) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hq.2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hq.2⟩)
        have hcard2 : ((Sset lam Fs E k ∩ L).card : ℝ) ≤
            ((Sset (lam / 2) ∅ E k ∩ L).card : ℝ) + ((C ∩ L).card : ℝ) := by
          have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          exact_mod_cast this
        by_cases hB : lam / 2 ≤ ((Sset (lam / 2) ∅ E k ∩ L).card : ℝ)
        · apply Finset.mem_union_left
          simp only [Sset, hk, dif_pos, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inl hB
        · apply Finset.mem_union_right
          have hCL : lam / 2 ≤ ((C ∩ L).card : ℝ) := by
            push Not at hB
            linarith
          rcases lamClosure_closed (lam / 2) (colNbhd Fs) ⟨k, hk⟩ j with h' | h'
          · exact absurd hCL (not_le.mpr h')
          · exact h' (self_mem_line _ j)
      · -- the column meets `F`: it lies in `F'`
        apply Finset.mem_union_right
        apply subset_lamClosure
        simp only [colNbhd, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨k, hk⟩, hne⟩
    · intro j hj
      simp [Sset, hk] at hj

end C39

theorem solution (u n : ℕ) (lam : ℝ) (hlam : 0 < lam) (E Fs : Finset (Fin u → Fin n)) (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ u) :
    Sset lam Fs E i ⊆ Sset (lam / 2) ∅ E i ∪ lamClosure (lam / 2) (colNbhd Fs) :=
  C39.main lam E Fs i

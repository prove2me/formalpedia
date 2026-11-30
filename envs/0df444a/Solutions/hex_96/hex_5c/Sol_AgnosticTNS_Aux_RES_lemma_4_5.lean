-- Prove2me | solution 1 for AgnosticTNS.Aux.RES.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:57:19.318958+00:00
-- url     : https://prove2.me/submissions/d7eb7c2d-22b5-435e-b090-a454b8eb1993

import Mathlib
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid

namespace AgnosticTNS.Aux.RESpf

variable {n : ℕ}

def desc (Ls : LearningSequence n) (k i : Fin Ls.L) : Prop :=
  Relation.ReflTransGen (fun a b : Fin Ls.L => a ∈ Ls.I b) k i

theorem desc_le (Ls : LearningSequence n) {k i : Fin Ls.L} (h : desc Ls k i) : k ≤ i := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (le_of_lt (Ls.I_lt _ _ hbc))

theorem desc_trans (Ls : LearningSequence n) {a b c : Fin Ls.L} (h1 : desc Ls a b)
    (h2 : desc Ls b c) : desc Ls a c := Relation.ReflTransGen.trans h1 h2

theorem mem_S_aux (Ls : LearningSequence n) : ∀ (m : ℕ) (i : Fin Ls.L), i.val = m →
    ∀ v, v ∈ Ls.S i ↔ ∃ k, desc Ls k i ∧ v ∈ Ls.F k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi v
    rw [Ls.S_eq i, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨c, hc, hv⟩)
      · exact ⟨i, Relation.ReflTransGen.refl, h⟩
      · have hlt : c.val < m := hi ▸ Ls.I_lt i c hc
        obtain ⟨k, hk, hkv⟩ := (ih c.val hlt c rfl v).1 hv
        exact ⟨k, Relation.ReflTransGen.tail hk hc, hkv⟩
    · rintro ⟨k, hk, hkv⟩
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hk with h | ⟨c, hkc, hc⟩
      · subst h; exact Or.inl hkv
      · have hlt : c.val < m := hi ▸ Ls.I_lt i c hc
        exact Or.inr ⟨c, hc, (ih c.val hlt c rfl v).2 ⟨k, hkc, hkv⟩⟩

theorem mem_S (Ls : LearningSequence n) (i : Fin Ls.L) (v : Fin n) :
    v ∈ Ls.S i ↔ ∃ k, desc Ls k i ∧ v ∈ Ls.F k := mem_S_aux Ls i.val i rfl v

theorem not_root_of_mem (Ls : LearningSequence n) {k c : Fin Ls.L} (h : k ∈ Ls.I c) :
    k.val ≠ Ls.L - 1 := by
  intro hk
  apply Ls.root_no_parent c
  have : k = ⟨Ls.L - 1, by have := Ls.L_pos; omega⟩ := Fin.ext hk
  rw [← this]; exact h

theorem desc_chain (Ls : LearningSequence n) {k i : Fin Ls.L} (h : desc Ls k i) :
    ∀ j, desc Ls k j → desc Ls i j ∨ desc Ls j i := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro j hj; exact Or.inl hj
  | head h' hrest ih =>
    rename_i a c
    intro j hj
    rcases Relation.ReflTransGen.cases_head hj with h | ⟨c', hac', hc'j⟩
    · subst h
      exact Or.inr (Relation.ReflTransGen.head h' hrest)
    · have hu := Ls.parent_unique a (not_root_of_mem Ls h')
      have : c = c' := hu.unique h' hac'
      subst this
      exact ih j hc'j

theorem S_sub_of_desc (Ls : LearningSequence n) {i j : Fin Ls.L} (h : desc Ls i j) :
    Ls.S i ⊆ Ls.S j := by
  intro v hv
  obtain ⟨k, hk, hkv⟩ := (mem_S Ls i v).1 hv
  exact (mem_S Ls j v).2 ⟨k, desc_trans Ls hk h, hkv⟩

theorem nested_or_disjoint (Ls : LearningSequence n) (i j : Fin Ls.L) :
    Disjoint (Ls.S i) (Ls.S j) ∨ desc Ls i j ∨ desc Ls j i := by
  by_cases hd : Disjoint (Ls.S i) (Ls.S j)
  · exact Or.inl hd
  · right
    obtain ⟨v, hvi, hvj⟩ := Finset.not_disjoint_iff.1 hd
    obtain ⟨k, hk, hkv⟩ := (mem_S Ls i v).1 hvi
    obtain ⟨k', hk', hkv'⟩ := (mem_S Ls j v).1 hvj
    have hkk : k = k' := by
      by_contra hne
      exact Finset.disjoint_left.1 (Ls.F_disjoint k k' hne) hkv hkv'
    subst hkk
    exact desc_chain Ls hk j hk'

end AgnosticTNS.Aux.RESpf

namespace AgnosticTNS.Aux.RESpf
open AgnosticTNS

variable {d n : ℕ} {Ls : LearningSequence n}

lemma R_sub_M (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ) (hv : run.IsValid p Λ) (i : Fin Ls.L) :
    run.R i ⊆ Mset Ls run.R i := by
  by_cases h : (Mset Ls run.R i).card ≤ p i
  · rw [hv.1 i h]
  · exact (hv.2.1 i (by omega)).1

lemma R_card (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ) (hv : run.IsValid p Λ) (i : Fin Ls.L) :
    (run.R i).card ≤ p i := by
  by_cases h : (Mset Ls run.R i).card ≤ p i
  · rw [hv.1 i h]; exact h
  · exact (hv.2.1 i (by omega)).2.1.le

lemma R_sub_S (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ) (hv : run.IsValid p Λ) :
    ∀ (m : ℕ) (i : Fin Ls.L), i.val = m → run.R i ⊆ Ls.S i := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    refine (R_sub_M run p Λ hv i).trans ?_
    unfold Mset
    rw [Ls.S_eq i]
    apply Finset.union_subset_union le_rfl
    intro v hv'
    rw [Finset.mem_biUnion] at hv' ⊢
    obtain ⟨j, hj, hvj⟩ := hv'
    exact ⟨j, hj, ih j.val (hi ▸ Ls.I_lt i j hj) j rfl hvj⟩

lemma M_sub_S (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ) (hv : run.IsValid p Λ) (i : Fin Ls.L) :
    Mset Ls run.R i ⊆ Ls.S i := by
  unfold Mset
  rw [Ls.S_eq i]
  intro v hv'
  rw [Finset.mem_union, Finset.mem_biUnion] at hv' ⊢
  rcases hv' with h | ⟨j, hj, hvj⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hj, R_sub_S run p Λ hv j.val j rfl hvj⟩

lemma covered (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ) (hv : run.IsValid p Λ) :
    ∀ (m : ℕ) (i : Fin Ls.L), i.val = m → ∀ v ∈ Ls.S i, v ∉ run.R i →
      ∃ k ≤ i, v ∈ Mset Ls run.R k \ run.R k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi v hvS hvR
    by_cases hM : v ∈ Mset Ls run.R i
    · exact ⟨i, le_rfl, Finset.mem_sdiff.2 ⟨hM, hvR⟩⟩
    · rw [Ls.S_eq i, Finset.mem_union, Finset.mem_biUnion] at hvS
      have hnot : ∀ j ∈ Ls.I i, v ∉ run.R j := fun j hj hvj =>
        hM (by unfold Mset; exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj, hvj⟩))
      rcases hvS with h | ⟨j, hj, hvj⟩
      · exact absurd (by unfold Mset; exact Finset.mem_union_left _ h) hM
      · have hlt := Ls.I_lt i j hj
        obtain ⟨k, hk, hkv⟩ := ih j.val (hi ▸ hlt) j rfl v hvj (hnot j hj)
        exact ⟨k, hk.trans hlt.le, hkv⟩

lemma M_disj_Q (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ) (hv : run.IsValid p Λ) :
    ∀ (m : ℕ) (i : Fin Ls.L), i.val = m → ∀ k, desc Ls k i → k ≠ i →
      Disjoint (Mset Ls run.R i) (Mset Ls run.R k \ run.R k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi k hki hne
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hki with h | ⟨c, hkc, hc⟩
    · exact absurd h.symm hne
    · have hQS : Mset Ls run.R k \ run.R k ⊆ Ls.S c :=
        Finset.sdiff_subset.trans ((M_sub_S run p Λ hv k).trans (S_sub_of_desc Ls hkc))
      have hRc : Disjoint (run.R c) (Mset Ls run.R k \ run.R k) := by
        by_cases hkc' : k = c
        · subst hkc'; exact Finset.disjoint_sdiff
        · exact (ih c.val (hi ▸ Ls.I_lt i c hc) c rfl k hkc hkc').mono_left
            (R_sub_M run p Λ hv c)
      unfold Mset
      rw [Finset.disjoint_union_left]
      refine ⟨(Ls.F_disjoint_S i c hc).mono_right hQS, ?_⟩
      rw [Finset.disjoint_biUnion_left]
      intro c' hc'
      by_cases hcc : c' = c
      · subst hcc; exact hRc
      · exact ((Ls.S_disjoint i c' hc' c hc hcc).mono_left
          (R_sub_S run p Λ hv c'.val c' rfl)).mono_right hQS

end AgnosticTNS.Aux.RESpf

open AgnosticTNS AgnosticTNS.Aux.RESpf in
theorem solution {d n : ℕ} {Ls : LearningSequence n} (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ)
    (hv : run.IsValid p Λ) :
    (∀ i, run.R i ⊆ Ls.S i ∧ (run.R i).card ≤ p i) ∧
    (∀ i, ∀ v ∈ Ls.S i, v ∉ run.R i → ∃ k ≤ i, v ∈ Mset Ls run.R k \ run.R k) ∧
    (∀ i j, i ≠ j → Disjoint (Mset Ls run.R i \ run.R i) (Mset Ls run.R j \ run.R j)) ∧
    (∀ i, (Mset Ls run.R i).card ≤ (Ls.F i).card + ∑ j ∈ Ls.I i, p j) := by
  refine ⟨fun i => ⟨R_sub_S run p Λ hv i.val i rfl, R_card run p Λ hv i⟩,
    fun i => covered run p Λ hv i.val i rfl, fun i j hij => ?_, fun i => ?_⟩
  · rcases nested_or_disjoint Ls i j with h | h | h
    · exact h.mono (Finset.sdiff_subset.trans (M_sub_S run p Λ hv i))
        (Finset.sdiff_subset.trans (M_sub_S run p Λ hv j))
    · exact ((M_disj_Q run p Λ hv j.val j rfl i h hij).mono_left Finset.sdiff_subset).symm
    · exact (M_disj_Q run p Λ hv i.val i rfl j h (Ne.symm hij)).mono_left Finset.sdiff_subset
  · unfold Mset
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => R_card run p Λ hv j)

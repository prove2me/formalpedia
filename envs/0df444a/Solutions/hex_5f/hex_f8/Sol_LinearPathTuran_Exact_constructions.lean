-- Prove2me | solution 1 for LinearPathTuran.Exact.constructions
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T16:08:02.811948+00:00
-- url     : https://prove2.me/submissions/615575c8-2997-440a-bfb6-8d73da256d71

import Mathlib
import Definitions.hex_3e.hex_4b.Def_LinearPathTuran_Exact_Setting

namespace TuranAux

open Finset LinearPathTuran.Exact

/-- pigeonhole: `t + 1` pairwise disjoint sets all meeting `S` force `#S ≥ t + 1`. -/
lemma pigeon {n t : ℕ} (S : Finset (Fin n)) (Q : Fin (t + 1) → Finset (Fin n))
    (hmeet : ∀ i, ¬ Disjoint (Q i) S) (hdisj : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) :
    t + 1 ≤ #S := by
  classical
  have hx : ∀ i, ∃ x, x ∈ Q i ∧ x ∈ S := by
    intro i
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp (hmeet i)
    exact ⟨x, hx1, hx2⟩
  choose f hf1 hf2 using hx
  let g : Fin (t + 1) → S := fun i => ⟨f i, hf2 i⟩
  have hg : Function.Injective g := by
    intro i j hij
    by_contra hne
    have : f i = f j := congrArg Subtype.val hij
    exact Finset.disjoint_left.mp (hdisj i j hne) (hf1 i) (this ▸ hf1 j)
  have := Fintype.card_le_of_injective g hg
  simpa using this

lemma choose_sum (n k : ℕ) (hk : 1 ≤ k) : ∀ t, t ≤ n →
    (n - t).choose k + ∑ i ∈ Icc 1 t, (n - i).choose (k - 1) = n.choose k := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    rw [Finset.sum_Icc_succ_top (by omega), ← ih (by omega)]
    have h1 : n - t = (n - (t + 1)) + 1 := by omega
    have hp : (n - (t + 1) + 1).choose k = (n - (t + 1)).choose (k - 1) + (n - (t + 1)).choose k := by
      have := Nat.choose_succ_succ (n - (t + 1)) (k - 1)
      simp only [Nat.succ_eq_add_one, show k - 1 + 1 = k by omega] at this
      exact this
    rw [h1, hp]
    ring

lemma card_star (n k : ℕ) (hk : 1 ≤ k) (S : Finset (Fin n)) :
    #(starFamily n k S) = fNum n k #S := by
  classical
  unfold starFamily fNum
  have htot := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n)).powersetCard k) (fun A => Disjoint A S)
  have hdis : ((univ : Finset (Fin n)).powersetCard k).filter (fun A => Disjoint A S) =
      (univ \ S).powersetCard k := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => ?_, h1⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact Finset.disjoint_left.mp h2 hx
    · rintro ⟨h1, h2⟩
      refine ⟨h2, Finset.disjoint_left.mpr fun x hx hxS => ?_⟩
      have := h1 hx
      simp [hxS] at this
  rw [hdis, Finset.card_powersetCard, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at htot
  have hS : #S ≤ n := by
    have := Finset.card_le_univ S; simpa using this
  rw [Finset.inter_univ] at htot
  have := choose_sum n k hk #S hS
  omega

lemma disj_of_far {n ℓ : ℕ} (P : Fin ℓ → Finset (Fin n))
    (hfar : ∀ i j : Fin ℓ, (i : ℕ) + 1 < j → Disjoint (P i) (P j)) (a b : Fin ℓ)
    (hab : (a : ℕ) + 1 < b ∨ (b : ℕ) + 1 < a) : Disjoint (P a) (P b) := by
  rcases hab with h | h
  · exact hfar a b h
  · exact (hfar b a h).symm

lemma card_X (n k : ℕ) (hk : 2 ≤ k) (S : Finset (Fin n)) (u v : Fin n) (hu : u ∉ S) (hv : v ∉ S)
    (huv : u ≠ v) :
    #(((univ : Finset (Fin n)).powersetCard k).filter (fun A => Disjoint A S ∧ u ∈ A ∧ v ∈ A)) =
      (n - #S - 2).choose (k - 2) := by
  classical
  set W := (univ \ S) \ {u, v} with hW
  have hWc : #W = n - #S - 2 := by
    rw [hW, Finset.card_sdiff, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
      Finset.inter_univ]
    · have : ({u, v} : Finset (Fin n)) ∩ (univ \ S) = {u, v} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hu⟩
          · exact ⟨Or.inr rfl, hv⟩
      rw [this, Finset.card_pair huv]
  rw [← hWc, ← Finset.card_powersetCard]
  symm
  apply Finset.card_bij (fun B _ => B ∪ {u, v})
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    have hBd : Disjoint B {u, v} := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      have := hB.1 hx
      rw [hW, Finset.mem_sdiff] at this
      exact this.2 hx2
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨?_, ?_, by simp, by simp⟩
    · rw [Finset.card_union_of_disjoint hBd, hB.2, Finset.card_pair huv]; omega
    · rw [Finset.disjoint_union_left]
      refine ⟨Finset.disjoint_left.mpr fun x hx hxS => ?_, ?_⟩
      · have := hB.1 hx
        simp [hW, hxS] at this
      · rw [Finset.disjoint_left]
        intro x hx hxS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu hxS
        · exact hv hxS
  · intro B hB B' hB' h
    rw [Finset.mem_powersetCard] at hB hB'
    have d1 : Disjoint B {u, v} := Finset.disjoint_left.mpr fun x hx hx2 => by
      have := hB.1 hx; rw [hW, Finset.mem_sdiff] at this; exact this.2 hx2
    have d2 : Disjoint B' {u, v} := Finset.disjoint_left.mpr fun x hx hx2 => by
      have := hB'.1 hx; rw [hW, Finset.mem_sdiff] at this; exact this.2 hx2
    have e1 : (B ∪ {u, v}) \ {u, v} = B := Finset.union_sdiff_cancel_right d1
    have e2 : (B' ∪ {u, v}) \ {u, v} = B' := Finset.union_sdiff_cancel_right d2
    rw [← e1, ← e2, h]
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
    have hsub : ({u, v} : Finset (Fin n)) ⊆ A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hA.2.2.1
      · exact hA.2.2.2
    refine ⟨A \ {u, v}, ?_, Finset.sdiff_union_of_subset hsub⟩
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [Finset.mem_sdiff] at hx
      rw [hW, Finset.mem_sdiff, Finset.mem_sdiff]
      exact ⟨⟨Finset.mem_univ x, Finset.disjoint_left.mp hA.2.1 hx.1⟩, hx.2⟩
    · rw [Finset.card_sdiff_of_subset hsub, hA.1, Finset.card_pair huv]

end TuranAux

open LinearPathTuran.Exact Finset

theorem solution (n k t : ℕ) (hk : 4 ≤ k) (ht : 1 ≤ t) :
    (∀ S : Finset (Fin n), #S = t →
        ¬ ContainsLinearPath (starFamily n k S) (2 * t + 1) ∧
          #(starFamily n k S) = fNum n k t) ∧
    (∀ (S : Finset (Fin n)) (u v : Fin n), #S = t → u ∉ S → v ∉ S → u ≠ v →
        ¬ ContainsLinearPath (evenFamily n k S u v) (2 * t + 2) ∧
          #(evenFamily n k S u v) = gNum n k t) := by
  classical
  have hk1 : 1 ≤ k := by omega
  constructor
  · intro S hS
    refine ⟨?_, by rw [TuranAux.card_star n k hk1 S, hS]⟩
    rintro ⟨P, hinj, hmem, hcons, hfar⟩
    have := TuranAux.pigeon (t := t) S (fun i => P ⟨2 * i.val, by omega⟩)
      (fun i => by
        have := hmem ⟨2 * i.val, by omega⟩
        unfold starFamily at this
        rw [Finset.mem_filter] at this
        exact this.2)
      (fun i j hij => TuranAux.disj_of_far P hfar _ _ (by
        have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp only; omega))
    omega
  · intro S u v hS hu hv huv
    have hdisjU : Disjoint (starFamily n k S)
        (((univ : Finset (Fin n)).powersetCard k).filter (fun A => Disjoint A S ∧ u ∈ A ∧ v ∈ A)) := by
      unfold starFamily
      rw [Finset.disjoint_filter]
      intro A _ h1 h2; exact h1 h2.1
    refine ⟨?_, ?_⟩
    · rintro ⟨P, hinj, hmem, hcons, hfar⟩
      let isX : Fin (2 * t + 2) → Prop := fun m => Disjoint (P m) S ∧ u ∈ P m ∧ v ∈ P m
      have hstar : ∀ m, ¬ isX m → ¬ Disjoint (P m) S := by
        intro m hm
        have := hmem m
        unfold evenFamily starFamily at this
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at this
        rcases this with h | h
        · exact h.2
        · exact absurd h.2 hm
      have honeX : ∀ a b, a ≠ b → isX a → isX b → False := by
        intro a b hab ha hb
        have hne : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
        by_cases hadj : (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a
        · have hc : #(P a ∩ P b) = 1 := by
            rcases hadj with h | h
            · exact hcons a b h
            · rw [Finset.inter_comm]; exact hcons b a h
          have : ({u, v} : Finset (Fin n)) ⊆ P a ∩ P b := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨ha.2.1, hb.2.1⟩
            · exact Finset.mem_inter.mpr ⟨ha.2.2, hb.2.2⟩
          have := Finset.card_le_card this
          rw [Finset.card_pair huv] at this
          omega
        · have hd := TuranAux.disj_of_far P hfar a b (by omega)
          exact Finset.disjoint_left.mp hd ha.2.1 hb.2.1
      by_cases hev : ∃ i : Fin (t + 1), isX ⟨2 * i.val, by omega⟩
      · obtain ⟨i0, hi0⟩ := hev
        have := TuranAux.pigeon (t := t) S (fun i => P ⟨2 * i.val + 1, by omega⟩)
          (fun i => hstar _ (fun hX => honeX _ _ (by
              intro h; have := congrArg Fin.val h; simp at this; omega) hi0 hX))
          (fun i j hij => TuranAux.disj_of_far P hfar _ _ (by
            have : i.val ≠ j.val := fun h => hij (Fin.ext h)
            simp only; omega))
        omega
      · push Not at hev
        have := TuranAux.pigeon (t := t) S (fun i => P ⟨2 * i.val, by omega⟩)
          (fun i => hstar _ (hev i))
          (fun i j hij => TuranAux.disj_of_far P hfar _ _ (by
            have : i.val ≠ j.val := fun h => hij (Fin.ext h)
            simp only; omega))
        omega
    · unfold evenFamily gNum
      rw [Finset.card_union_of_disjoint hdisjU, TuranAux.card_star n k hk1 S, hS,
        TuranAux.card_X n k (by omega) S u v hu hv huv, hS]

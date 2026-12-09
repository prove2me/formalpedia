-- Prove2me | solution 1 for Hsu2026.lemma1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:46:21.877177+00:00
-- url     : https://prove2.me/submissions/761fab71-5ac6-41db-8db3-49dafbc021ae

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

lemma l1_prod_snoc {n k : ℕ} (As : Fin (k + 1) → Mat n) :
    (List.ofFn As).prod = (List.ofFn fun t : Fin k => As t.castSucc).prod * As (Fin.last k) := by
  rw [List.ofFn_succ', List.prod_concat]

lemma l1_prod_nonneg {n k : ℕ} (As : Fin k → Mat n) (h : ∀ t, ∀ a b, 0 ≤ As t a b) :
    ∀ a b, 0 ≤ (List.ofFn As).prod a b := by
  induction k with
  | zero =>
    intro a b
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro a b
    rw [l1_prod_snoc, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ =>
      mul_nonneg (ih (fun t => As t.castSucc) (fun t => h _) a m) (h _ m b)

lemma l1_cons_mul {n : ℕ} (M A : Mat n) (hM : ∀ a b, 0 ≤ M a b) (hA : ∀ a b, 0 ≤ A a b)
    (I : Finset (Fin n)) :
    consequent (M * A) I = consequent A (consequent M I) := by
  ext l
  simp only [consequent, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hpos⟩
    rw [Matrix.mul_apply] at hpos
    obtain ⟨m, _, hm⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos :
      ∑ m : Fin n, (0 : ℝ) < ∑ m, M i m * A m l)
    refine ⟨m, ⟨i, hi, ?_⟩, ?_⟩
    · rcases (hM i m).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hm; exact absurd hm (lt_irrefl 0)
    · rcases (hA m l).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hm; exact absurd hm (lt_irrefl 0)
  · rintro ⟨m, ⟨i, hi, him⟩, hml⟩
    refine ⟨i, hi, ?_⟩
    rw [Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos him hml)
      (Finset.single_le_sum (f := fun m => M i m * A m l)
        (fun m _ => mul_nonneg (hM i m) (hA m l)) (Finset.mem_univ m))

lemma l1_cons_mono {n : ℕ} (A : Mat n) {I J : Finset (Fin n)} (h : I ⊆ J) :
    consequent A I ⊆ consequent A J := by
  intro l
  simp only [consequent, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨i, hi, hp⟩
  exact ⟨i, h hi, hp⟩

lemma l1_cons_nonempty {n : ℕ} (A : Mat n) (hA : IsStochastic A) {I : Finset (Fin n)}
    (hI : I.Nonempty) : (consequent A I).Nonempty := by
  obtain ⟨i, hi⟩ := hI
  have hs := hA.2 i
  have : ∃ l, 0 < A i l := by
    by_contra hc
    push Not at hc
    have : ∑ l, A i l ≤ 0 := Finset.sum_nonpos fun l _ => hc l
    linarith
  obtain ⟨l, hl⟩ := this
  exact ⟨l, by simp only [consequent, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hi, hl⟩⟩

lemma l1_cons_one {n : ℕ} (I : Finset (Fin n)) : consequent (1 : Mat n) I = I := by
  ext l
  simp only [consequent, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Matrix.one_apply]
  constructor
  · rintro ⟨i, hi, hp⟩
    split_ifs at hp with h
    · rwa [← h]
    · exact absurd hp (lt_irrefl 0)
  · intro hl
    exact ⟨l, hl, by simp⟩

lemma l1_main {n : ℕ} (K : Set (Mat n)) (hK : IsCrossSarymsakov K) (i j : Fin n) :
    ∀ k (As Bs : Fin k → Mat n), (∀ t, As t ∈ K) → (∀ t, Bs t ∈ K) →
      (consequent (List.ofFn As).prod {i} ∩ consequent (List.ofFn Bs).prod {j}).Nonempty ∨
      (Disjoint (consequent (List.ofFn As).prod {i}) (consequent (List.ofFn Bs).prod {j}) ∧
        (consequent (List.ofFn As).prod {i}).Nonempty ∧
        (consequent (List.ofFn Bs).prod {j}).Nonempty ∧
        k + 2 ≤ (consequent (List.ofFn As).prod {i} ∪ consequent (List.ofFn Bs).prod {j}).card) := by
  obtain ⟨_, hstoch, hpair⟩ := hK
  intro k
  induction k with
  | zero =>
    intro As Bs _ _
    simp only [List.ofFn_zero, List.prod_nil, l1_cons_one]
    by_cases hij : i = j
    · left; subst hij; simp
    · right
      refine ⟨Finset.disjoint_singleton.2 hij, by simp, by simp, ?_⟩
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.2 hij)]
      simp
  | succ k ih =>
    intro As Bs hA hB
    have hAn : ∀ t, ∀ a b, 0 ≤ As t a b := fun t => (hstoch _ (hA t)).1
    have hBn : ∀ t, ∀ a b, 0 ≤ Bs t a b := fun t => (hstoch _ (hB t)).1
    rw [l1_prod_snoc As, l1_prod_snoc Bs,
      l1_cons_mul _ _ (l1_prod_nonneg _ fun t => hAn _) (hAn _),
      l1_cons_mul _ _ (l1_prod_nonneg _ fun t => hBn _) (hBn _)]
    set A := As (Fin.last k)
    set B := Bs (Fin.last k)
    have hAK : A ∈ K := hA _
    have hBK : B ∈ K := hB _
    obtain ⟨h7, h89⟩ := hpair A hAK B hBK
    rcases ih (fun t => As t.castSucc) (fun t => Bs t.castSucc) (fun t => hA _) (fun t => hB _)
      with hint | ⟨hdis, hX, hY, hcard⟩
    · left
      obtain ⟨l, hl⟩ := hint
      rw [Finset.mem_inter] at hl
      obtain ⟨m, hm⟩ := h7 l
      rw [Finset.mem_inter] at hm
      exact ⟨m, Finset.mem_inter.2
        ⟨l1_cons_mono A (Finset.singleton_subset_iff.2 hl.1) hm.1,
         l1_cons_mono B (Finset.singleton_subset_iff.2 hl.2) hm.2⟩⟩
    · rcases h89 _ _ hX hY hdis with h | h
      · left; exact h
      · by_cases h' : (consequent A (consequent (List.ofFn fun t : Fin k => As t.castSucc).prod {i}) ∩
            consequent B (consequent (List.ofFn fun t : Fin k => Bs t.castSucc).prod {j})).Nonempty
        · left; exact h'
        · right
          refine ⟨?_, l1_cons_nonempty A (hstoch _ hAK) hX,
            l1_cons_nonempty B (hstoch _ hBK) hY, by omega⟩
          rw [Finset.disjoint_iff_inter_eq_empty]
          exact Finset.not_nonempty_iff_eq_empty.1 h'

theorem solution {n : ℕ} (hn : 2 ≤ n) (K : Set (Mat n)) (hK : IsCrossSarymsakov K)
    (As Bs : Fin (n - 1) → Mat n) (hA : ∀ t, As t ∈ K) (hB : ∀ t, Bs t ∈ K) (i j : Fin n) :
    ∃ l, 0 < (List.ofFn As).prod i l ∧ 0 < (List.ofFn Bs).prod j l := by
  rcases l1_main K hK i j (n - 1) As Bs hA hB with h | ⟨_, _, _, hcard⟩
  · obtain ⟨l, hl⟩ := h
    simp only [Finset.mem_inter, consequent, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, exists_eq_left] at hl
    exact ⟨l, hl.1, hl.2⟩
  · exfalso
    have := Finset.card_le_univ
      (consequent (List.ofFn As).prod {i} ∪ consequent (List.ofFn Bs).prod {j})
    simp at this
    omega

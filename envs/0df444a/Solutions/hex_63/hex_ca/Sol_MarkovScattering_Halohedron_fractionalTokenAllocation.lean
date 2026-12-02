-- Prove2me | solution 1 for MarkovScattering.Halohedron.fractionalTokenAllocation
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T14:08:38.775379+00:00
-- url     : https://prove2.me/submissions/b70b83f5-2dd3-48ee-bad6-a780cf625adf

import Mathlib

open scoped BigOperators
open Finset

private theorem fill {I : Type} [Fintype I] [DecidableEq I] (f : Finset I → ℝ)
    (h0 : f ∅ = 0) (hn : ∀ S, 0 ≤ f S)
    (hsub : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (T : Finset I) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i ∉ T, a i = 0) ∧
      (∀ S, ∑ i ∈ S, a i ≤ f S) ∧ ∃ B, T ⊆ B ∧ ∑ i ∈ B, a i = f B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simpa using hn, ∅, by simp, by simpa using h0.symm⟩
  | @insert k T hk ih =>
    obtain ⟨a, ha, supp, feas, B, hTB, eqB⟩ := ih
    let slack (S : Finset I) := f S - ∑ i ∈ S, a i
    let sets := (univ : Finset (Finset I)).filter (k ∈ ·)
    have hmem (S : Finset I) : S ∈ sets ↔ k ∈ S := by simp [sets]
    obtain ⟨C, hC, hmin⟩ := exists_min_image sets slack ⟨{k}, (hmem _).2 (by simp)⟩
    have hδ : 0 ≤ slack C := sub_nonneg.mpr (feas C)
    let b (i : I) := a i + if k = i then slack C else 0
    have mass (S : Finset I) : ∑ i ∈ S, b i = (∑ i ∈ S, a i) + if k ∈ S then slack C else 0 := by
      simp [b, sum_add_distrib]
    have hb (S : Finset I) : ∑ i ∈ S, b i ≤ f S := by
      rw [mass]; split_ifs with h
      · have := hmin S ((hmem S).2 h); dsimp [slack] at this ⊢; linarith
      · simpa using feas S
    refine ⟨b, fun i => add_nonneg (ha i) (by split_ifs <;> positivity), ?_, hb, B ∪ C, ?_, ?_⟩
    · intro i hi; simp only [mem_insert, not_or] at hi
      simp [b, supp i hi.2, Ne.symm hi.1]
    · exact insert_subset ((mem_union_right B) ((hmem C).1 hC)) (hTB.trans subset_union_left)
    · have tightB : ∑ i ∈ B, b i = f B := by
        apply le_antisymm (hb B); rw [mass, eqB]; split_ifs <;> linarith
      have tightC : ∑ i ∈ C, b i = f C := by rw [mass, if_pos ((hmem C).1 hC)]; simp [slack]
      have sums : (∑ i ∈ B ∪ C, b i) + (∑ i ∈ B ∩ C, b i) = _ := sum_union_inter (s₁ := B) (s₂ := C) (f := b)
      exact le_antisymm (hb _) (by linarith [hsub B C, hb (B ∩ C)])

private def demand {I : Type} [DecidableEq I] (ts : Finset (Finset I)) (c : Finset I → ℝ) (S : Finset I) : ℝ :=
  ∑ T ∈ ts, if T ⊆ S then c T else 0

private theorem demand_super {I : Type} [DecidableEq I] (ts : Finset (Finset I)) (c : Finset I → ℝ)
    (hc : ∀ T ∈ ts, 0 ≤ c T) (A B : Finset I) :
    demand ts c A + demand ts c B ≤ demand ts c (A ∪ B) + demand ts c (A ∩ B) := by
  unfold demand; rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_le_sum
  intro T hT
  have hu₁ (h : T ⊆ A) : T ⊆ A ∪ B := h.trans subset_union_left
  have hu₂ (h : T ⊆ B) : T ⊆ A ∪ B := h.trans subset_union_right
  by_cases h₁ : T ⊆ A <;> by_cases h₂ : T ⊆ B <;> simp [subset_inter_iff, *]
  split_ifs <;> linarith [hc T hT]

private theorem allocate {I : Type} [Fintype I] [DecidableEq I] (ts : Finset (Finset I)) (c : Finset I → ℝ)
    (hc : ∀ T ∈ ts, 0 ≤ c T) (y : I → ℝ)
    (cuts : ∀ S, demand ts c S ≤ ∑ i ∈ S, y i) :
    ∃ alloc : Finset I → I → ℝ,
      (∀ T ∈ ts, ∀ i, 0 ≤ alloc T i) ∧ (∀ T ∈ ts, ∀ i, i ∉ T → alloc T i = 0) ∧
      (∀ T ∈ ts, ∑ i, alloc T i = c T) ∧ (∀ i, ∑ T ∈ ts, alloc T i ≤ y i) := by
  classical
  induction ts using Finset.induction_on generalizing y with
  | empty =>
    refine ⟨0, by simp, by simp, by simp, fun i => ?_⟩
    simpa [demand] using cuts {i}
  | @insert T ts hT ih =>
    have hc' (U) (hU : U ∈ ts) := hc U (mem_insert_of_mem hU)
    have ht := hc T (mem_insert_self ..)
    let f (S : Finset I) := (∑ i ∈ S, y i) - demand ts c S
    have hcut (S : Finset I) : (if T ⊆ S then c T else 0) ≤ f S := by
      have := cuts S; simp only [demand, sum_insert hT] at this; dsimp [f, demand]; linarith
    have hf (S) : 0 ≤ f S := le_trans (by split_ifs <;> linarith : 0 ≤ if T ⊆ S then c T else 0) (hcut S)
    have hzero : f ∅ = 0 := by
      apply le_antisymm _ (hf _)
      simp only [f, sum_empty, zero_sub, neg_nonpos, demand]
      exact sum_nonneg fun U hu => by split_ifs <;> linarith [hc' U hu]
    have sub (A B) : f (A ∪ B) + f (A ∩ B) ≤ f A + f B := by
      dsimp [f]; linarith [demand_super ts c hc' A B, sum_union_inter (s₁ := A) (s₂ := B) (f := y)]
    obtain ⟨a, ha, supp, feas, B, hTB, tight⟩ := fill f hzero hf sub T
    have htotal : ∑ i, a i = f B := by
      rw [← tight]; exact (sum_subset (subset_univ B) fun i _ hi => supp i (fun h => hi (hTB h))).symm
    have hcB : c T ≤ f B := by simpa [hTB] using hcut B
    let t := c T / f B
    have ht₀ : 0 ≤ t := div_nonneg ht (hf B)
    have ht₁ : t ≤ 1 := div_le_one_of_le₀ hcB (hf B)
    let b (i : I) := t * a i
    have hb (i) : 0 ≤ b i := mul_nonneg ht₀ (ha i)
    have hba (i) : b i ≤ a i := mul_le_of_le_one_left (ha i) ht₁
    have bsum : ∑ i, b i = c T := by
      simp only [b, ← mul_sum, htotal, t]
      by_cases he : f B = 0
      · have : c T = 0 := by linarith
        simp [this]
      · exact div_mul_cancel₀ _ he
    have remcut (S) : demand ts c S ≤ ∑ i ∈ S, (y i - b i) := by
      rw [sum_sub_distrib]
      have := (sum_le_sum (s := S) (fun i _ => hba i)).trans (feas S)
      dsimp [f] at this; linarith
    obtain ⟨alloc, hpos, hsupp, hsum, hcol⟩ := ih hc' _ remcut
    let res (U : Finset I) (i : I) := if U = T then b i else alloc U i
    refine ⟨res, ?_, ?_, ?_, ?_⟩
    · intro U hU i; rcases mem_insert.mp hU with rfl | h
      · simpa [res] using hb i
      · simpa [res, ne_of_mem_of_not_mem h hT] using hpos U h i
    · intro U hU i hi; rcases mem_insert.mp hU with rfl | h
      · simp [res, b, supp i hi]
      · simpa [res, ne_of_mem_of_not_mem h hT] using hsupp U h i hi
    · intro U hU; rcases mem_insert.mp hU with rfl | h
      · simpa [res] using bsum
      · simpa [res, ne_of_mem_of_not_mem h hT] using hsum U h
    · intro i; rw [sum_insert hT]; have h : ∑ U ∈ ts, res U i = ∑ U ∈ ts, alloc U i :=
                                sum_congr rfl fun U hU => by simp [res, ne_of_mem_of_not_mem hU hT]
      rw [h]; simp only [res, if_true]; linarith [hcol i]

theorem solution
    {n : ℕ} (tokens : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ) (y : Fin n → ℝ)
    (hc : ∀ T ∈ tokens, 0 ≤ c T) (_hy : ∀ i, 0 ≤ y i) :
    (∀ S : Finset (Fin n), (∑ T ∈ tokens.filter (fun T => T ⊆ S), c T) ≤ ∑ i ∈ S, y i) ↔
    ∃ alloc : Finset (Fin n) → Fin n → ℝ,
      (∀ T ∈ tokens, ∀ i, 0 ≤ alloc T i) ∧
      (∀ T ∈ tokens, ∀ i, i ∉ T → alloc T i = 0) ∧
      (∀ T ∈ tokens, ∑ i, alloc T i = c T) ∧
      (∀ i, (∑ T ∈ tokens, alloc T i) ≤ y i) := by
  classical
  constructor
  · intro cuts; apply allocate tokens c hc y
    simpa [demand, sum_filter] using cuts
  · rintro ⟨a, ha, hs, hm, hcap⟩ S
    calc
      _ = ∑ T ∈ tokens.filter (· ⊆ S), ∑ i ∈ S, a T i := by
        apply sum_congr rfl; intro T hT
        obtain ⟨hT, hTS⟩ := mem_filter.mp hT
        rw [← hm T hT]; exact (sum_subset (subset_univ S) fun i _ hi => hs T hT i (fun h => hi (hTS h))).symm
      _ = _ := sum_comm
      _ ≤ ∑ i ∈ S, ∑ T ∈ tokens, a T i := sum_le_sum fun i _ =>
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT _ => ha T hT i
      _ ≤ _ := sum_le_sum fun i _ => hcap i

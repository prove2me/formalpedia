-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Parts.coalesce_preserves_rooted_cuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:24:09.498133+00:00
-- url     : https://prove2.me/submissions/dcbf9d09-9eea-4e53-b2e1-bf650d40b799

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTCoal

lemma weight_nonneg (G : Network) (hV : G.Valid) (A C : Finset ℕ) : 0 ≤ weight G A C := by
  unfold weight
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  split_ifs
  · exact (hV e he).2.2
  · exact le_refl 0

lemma filter_map_sum {α : Type} (P : α → Prop) [DecidablePred P] (f : α → ℝ) (l : List α) :
    ((l.filter fun a => decide (P a)).map f).sum = (l.map fun a => if P a then f a else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

/-- pair decomposition of a list of arc records with endpoints in V -/
lemma pair_decomp (V A B : Finset ℕ) (l : List Arc)
    (hl : ∀ e ∈ l, e.tail ∈ V ∧ e.head ∈ V) :
    ((V ×ˢ V).sum fun p => if p.1 ∈ A ∧ p.2 ∈ B then
        (l.map fun e => if e.tail ∈ ({p.1} : Finset ℕ) ∧ e.head ∈ ({p.2} : Finset ℕ)
          then e.capacity else 0).sum else 0) =
      (l.map fun e => if e.tail ∈ A ∧ e.head ∈ B then e.capacity else 0).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))]
    have hsplit : ∀ p : ℕ × ℕ, (if p.1 ∈ A ∧ p.2 ∈ B then
        (if e.tail ∈ ({p.1} : Finset ℕ) ∧ e.head ∈ ({p.2} : Finset ℕ) then e.capacity else 0) +
          (l.map fun e => if e.tail ∈ ({p.1} : Finset ℕ) ∧ e.head ∈ ({p.2} : Finset ℕ)
            then e.capacity else 0).sum else 0) =
        (if (e.tail, e.head) = p then (if e.tail ∈ A ∧ e.head ∈ B then e.capacity else 0) else 0) +
        (if p.1 ∈ A ∧ p.2 ∈ B then
          (l.map fun e => if e.tail ∈ ({p.1} : Finset ℕ) ∧ e.head ∈ ({p.2} : Finset ℕ)
            then e.capacity else 0).sum else 0) := by
      intro p
      obtain ⟨a, b⟩ := p
      simp only [mem_singleton, Prod.mk.injEq]
      by_cases h1 : a ∈ A ∧ b ∈ B
      · by_cases h2 : e.tail = a ∧ e.head = b
        · obtain ⟨rfl, rfl⟩ := h2
          simp [h1]
        · simp [h1, h2]
      · by_cases h2 : e.tail = a ∧ e.head = b
        · obtain ⟨rfl, rfl⟩ := h2
          simp [h1]
        · simp [h1, h2]
    rw [sum_congr rfl (fun p _ => hsplit p), sum_add_distrib, sum_ite_eq]
    obtain ⟨ht, hh⟩ := hl e (List.mem_cons_self ..)
    rw [if_pos (mem_product.mpr ⟨ht, hh⟩)]

end CCTCoal

open CCTCoal in
theorem solution (G : Network) (hV : G.Valid) (r : ℕ) :
    -- coalescing keeps the vertex set and yields a valid network ...
    (coalesce G r).vertices = G.vertices ∧ (coalesce G r).Valid ∧
    -- ... without loops, arcs entering r or nonpositive records ...
    (∀ e ∈ (coalesce G r).arcs, e.tail ≠ e.head ∧ e.head ≠ r ∧ 0 < e.capacity) ∧
    -- ... with at most one record per ordered pair ...
    ((coalesce G r).arcs.map fun e => (e.tail, e.head)).Nodup ∧
    -- ... and it preserves every rooted cut value
    ∀ X : Finset ℕ, r ∉ X → cut (coalesce G r) X = cut G X := by
  classical
  have hmem : ∀ e ∈ (coalesce G r).arcs, ∃ p ∈ G.vertices ×ˢ G.vertices,
      (p.1 ≠ p.2 ∧ p.2 ≠ r ∧ 0 < weight G {p.1} {p.2}) ∧
        e = ⟨p.1, p.2, weight G {p.1} {p.2}⟩ := by
    intro e he
    unfold coalesce at he
    simp only [List.mem_map, List.mem_filter, mem_toList, decide_eq_true_eq] at he
    obtain ⟨p, ⟨hp, hP⟩, rfl⟩ := he
    exact ⟨p, by simpa [Finset.product_eq_sprod] using hp, hP, rfl⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, hP, rfl⟩ := hmem e he
    rw [mem_product] at hp
    exact ⟨hp.1, hp.2, hP.2.2.le⟩
  · intro e he
    obtain ⟨p, -, hP, rfl⟩ := hmem e he
    exact hP
  · unfold coalesce
    rw [List.map_map]
    have : ((fun e : Arc => (e.tail, e.head)) ∘ fun p : ℕ × ℕ =>
        (⟨p.1, p.2, weight G {p.1} {p.2}⟩ : Arc)) = id := by
      funext p; rfl
    rw [this, List.map_id]
    exact (nodup_toList _).filter _
  · intro X hrX
    have hdec := pair_decomp G.vertices (G.vertices \ X) X G.arcs (fun e he => ⟨(hV e he).1, (hV e he).2.1⟩)
    show weight (coalesce G r) (G.vertices \ X) X = weight G (G.vertices \ X) X
    unfold weight
    rw [← hdec]
    unfold coalesce
    simp only [List.map_map]
    rw [filter_map_sum, sum_map_toList]
    rw [show G.vertices.product G.vertices = G.vertices ×ˢ G.vertices from rfl]
    apply sum_congr rfl
    intro p hp
    simp only [Function.comp, mem_sdiff]
    have hw : 0 ≤ weight G {p.1} {p.2} := weight_nonneg G hV _ _
    by_cases h1 : p.1 ≠ p.2 ∧ p.2 ≠ r ∧ 0 < weight G {p.1} {p.2}
    · rw [if_pos h1]
      rfl
    · rw [if_neg h1]
      by_cases h2 : (p.1 ∈ G.vertices ∧ p.1 ∉ X) ∧ p.2 ∈ X
      · rw [if_pos h2]
        have hne : p.1 ≠ p.2 := fun h => h2.1.2 (h ▸ h2.2)
        have hr2 : p.2 ≠ r := fun h => hrX (h ▸ h2.2)
        have hw0 : weight G {p.1} {p.2} = 0 := by
          by_contra hw0
          exact h1 ⟨hne, hr2, lt_of_le_of_ne hw (Ne.symm hw0)⟩
        unfold weight at hw0
        exact hw0.symm
      · rw [if_neg h2]

-- Prove2me | solution 1 for FoundationsML.MultiClass.output_code_design_vertex_cover_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:22:00.486673+00:00
-- url     : https://prove2.me/submissions/c743e311-0c05-43e3-ad1a-11a0643ef94b

import Mathlib

open Finset

theorem solution {n : ℕ} (E : Finset (Fin n × Fin n)) (hE : ∀ p ∈ E, p.1 ≠ p.2) (q : ℕ) :
    let x : Fin n ⊕ Fin n ⊕ Unit := Sum.inr (Sum.inr ())
    let score : (Fin 2 → (Fin n ⊕ Fin n ⊕ Unit) → Bool) → Fin 2 →
        Finset (Fin n ⊕ Fin n ⊕ Unit) → ℕ :=
      fun M r S => ∑ t ∈ S, (M r t).toNat
    let E1 : Fin n × Fin n → Finset (Fin n ⊕ Fin n ⊕ Unit) := fun p => {Sum.inl p.1, Sum.inl p.2, x}
    let E2 : Fin n × Fin n → Finset (Fin n ⊕ Fin n ⊕ Unit) :=
      fun p => {Sum.inr (Sum.inl p.1), Sum.inr (Sum.inl p.2), x}
    let N : Fin n → Finset (Fin n ⊕ Fin n ⊕ Unit) := fun v => {Sum.inl v, Sum.inr (Sum.inl v), x}
    -- an example of class 1 is correct iff row 0 scores strictly higher; class 2 symmetrically
    let mis1 : (Fin 2 → (Fin n ⊕ Fin n ⊕ Unit) → Bool) → Finset (Fin n ⊕ Fin n ⊕ Unit) → ℕ :=
      fun M S => if score M 1 S < score M 0 S then 0 else 1
    let mis2 : (Fin 2 → (Fin n ⊕ Fin n ⊕ Unit) → Bool) → Finset (Fin n ⊕ Fin n ⊕ Unit) → ℕ :=
      fun M S => if score M 0 S < score M 1 S then 0 else 1
    let mistakes : (Fin 2 → (Fin n ⊕ Fin n ⊕ Unit) → Bool) → ℕ := fun M =>
      ∑ p ∈ E, (mis1 M (E1 p) + mis1 M (E2 p)) + ∑ v, mis2 M (N v)
    (∃ U : Finset (Fin n), (∀ p ∈ E, p.1 ∈ U ∨ p.2 ∈ U) ∧ U.card ≤ q) ↔
      (∃ M : Fin 2 → (Fin n ⊕ Fin n ⊕ Unit) → Bool, mistakes M ≤ q) := by
  intro x score E1 E2 N mis1 mis2 mistakes
  -- three-element scores
  have sE1 : ∀ M r p, p ∈ E → score M r (E1 p) =
      (M r (Sum.inl p.1)).toNat + (M r (Sum.inl p.2)).toNat + (M r x).toNat := by
    intro M r p hp
    have h := hE p hp
    simp only [score, E1, x]
    rw [sum_insert (by simp [h]), sum_insert (by simp), sum_singleton]; ring
  have sE2 : ∀ M r p, p ∈ E → score M r (E2 p) =
      (M r (Sum.inr (Sum.inl p.1))).toNat + (M r (Sum.inr (Sum.inl p.2))).toNat + (M r x).toNat := by
    intro M r p hp
    have h := hE p hp
    simp only [score, E2, x]
    rw [sum_insert (by simp [h]), sum_insert (by simp), sum_singleton]; ring
  have sN : ∀ M r v, score M r (N v) =
      (M r (Sum.inl v)).toNat + (M r (Sum.inr (Sum.inl v))).toNat + (M r x).toNat := by
    intro M r v
    simp only [score, N, x]
    rw [sum_insert (by simp), sum_insert (by simp), sum_singleton]; ring
  constructor
  · rintro ⟨U, hcov, hcard⟩
    set M : Fin 2 → (Fin n ⊕ Fin n ⊕ Unit) → Bool := fun r t =>
      match r, t with
      | 0, Sum.inl v => decide (v ∈ U)
      | 0, Sum.inr (Sum.inl v) => decide (v ∈ U)
      | 0, Sum.inr (Sum.inr _) => true
      | 1, Sum.inl v => !decide (v ∈ U)
      | 1, Sum.inr (Sum.inl v) => !decide (v ∈ U)
      | 1, Sum.inr (Sum.inr _) => false with hM
    refine ⟨M, ?_⟩
    have hedge : ∀ p ∈ E, mis1 M (E1 p) + mis1 M (E2 p) = 0 := by
      intro p hp
      simp only [mis1]
      rw [sE1 M 1 p hp, sE1 M 0 p hp, sE2 M 1 p hp, sE2 M 0 p hp]
      rcases hcov p hp with h | h <;> by_cases h' : p.1 ∈ U <;> by_cases h'' : p.2 ∈ U <;>
        simp_all [M, x]
    have hnode : ∀ v, mis2 M (N v) = if v ∈ U then 1 else 0 := by
      intro v
      simp only [mis2]
      rw [sN M 0 v, sN M 1 v]
      by_cases h : v ∈ U <;> simp [M, x, h]
    show ∑ p ∈ E, (mis1 M (E1 p) + mis1 M (E2 p)) + ∑ v, mis2 M (N v) ≤ q
    rw [sum_congr rfl hedge, sum_const_zero, zero_add]
    simp_rw [hnode]
    rw [sum_boole]
    simpa using hcard
  · rintro ⟨M, hM⟩
    set A : Finset (Fin n) := univ.filter fun v => mis2 M (N v) = 1
    set B : Finset (Fin n × Fin n) := E.filter fun p => mis1 M (E1 p) = 1 ∨ mis1 M (E2 p) = 1
    refine ⟨A ∪ B.image Prod.fst, fun p hp => ?_, ?_⟩
    · by_cases hb : mis1 M (E1 p) = 1 ∨ mis1 M (E2 p) = 1
      · left; exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨hp, hb⟩))
      by_cases h1 : mis2 M (N p.1) = 1
      · left; exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩)
      by_cases h2 : mis2 M (N p.2) = 1
      · right; exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h2⟩)
      exfalso
      push Not at hb
      simp only [mis1, mis2] at hb h1 h2
      rw [sE1 M 1 p hp, sE1 M 0 p hp, sE2 M 1 p hp, sE2 M 0 p hp] at hb
      rw [sN M 0, sN M 1] at h1 h2
      split_ifs at hb h1 h2 with c1 c2 c3 c4 <;> simp_all <;> omega
    · have hmis1 : ∀ M S, mis1 M S ≤ 1 := fun M S => by simp only [mis1]; split_ifs <;> omega
      have hmis2 : ∀ M S, mis2 M S ≤ 1 := fun M S => by simp only [mis2]; split_ifs <;> omega
      have hA : A.card = ∑ v, mis2 M (N v) := by
        rw [card_eq_sum_ones, sum_filter]
        refine sum_congr rfl fun v _ => ?_
        have := hmis2 M (N v)
        split_ifs with h <;> omega
      have hB : B.card ≤ ∑ p ∈ E, (mis1 M (E1 p) + mis1 M (E2 p)) := by
        rw [card_eq_sum_ones, sum_filter]
        refine sum_le_sum fun p _ => ?_
        split_ifs with h <;> omega
      calc (A ∪ B.image Prod.fst).card ≤ A.card + (B.image Prod.fst).card := card_union_le _ _
        _ ≤ A.card + B.card := by gcongr; exact card_image_le
        _ ≤ q := by
          show A.card + B.card ≤ q
          have : mistakes M = ∑ p ∈ E, (mis1 M (E1 p) + mis1 M (E2 p)) + ∑ v, mis2 M (N v) := rfl
          omega

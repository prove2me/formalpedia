-- Prove2me | solution 1 for RamseyOddLinked.ramsey_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:12:24.928949+00:00
-- url     : https://prove2.me/submissions/bfcdcf42-6efb-4c54-8d03-09b7bd9348d8

import Mathlib
import Definitions.hex_25.hex_ee.Def_RamseyOddLinked_Defs

open SimpleGraph RamseyOddLinked

namespace RamseyOddSolB

/-- Two cliques `{x | x < a}` and `{x | a ≤ x}` on `Fin N`. -/
def sideGraph (N a : ℕ) : SimpleGraph (Fin N) where
  Adj x y := x ≠ y ∧ (x.val < a ↔ y.val < a)
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

lemma sideGraph_adj {N a : ℕ} {x y : Fin N} :
    (sideGraph N a).Adj x y ↔ x ≠ y ∧ (x.val < a ↔ y.val < a) := Iff.rfl

lemma card_lo {X : Type*} [Fintype X] {N a : ℕ} (ψ : X → Fin N) (hψ : Function.Injective ψ)
    (h : ∀ x, (ψ x).val < a) : Fintype.card X ≤ a := by
  have := Fintype.card_le_of_injective (fun x => (⟨(ψ x).val, h x⟩ : Fin a))
    (by intro x y e; apply hψ; ext; simpa using congrArg Fin.val e)
  simpa using this

lemma card_hi {X : Type*} [Fintype X] {N a : ℕ} (ψ : X → Fin N) (hψ : Function.Injective ψ)
    (h : ∀ x, ¬ (ψ x).val < a) : Fintype.card X ≤ N - a := by
  have := Fintype.card_le_of_injective
    (fun x => (⟨(ψ x).val - a, by have := (ψ x).isLt; have := h x; omega⟩ : Fin (N - a)))
    (by
      intro x y e
      apply hψ
      have e' := congrArg Fin.val e
      have := h x; have := h y
      simp only at e'
      ext; omega)
  simpa using this

section
variable (n m p : ℕ)

local notation "VT" => Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)

lemma adj_path (i : ℕ) (hi : i + 1 < 2 * p + 1) :
    (oddLinkedDoubleStar n m p).Adj (.inl ⟨i, by omega⟩) (.inl ⟨i + 1, hi⟩) := by
  simp [oddLinkedDoubleStar, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]

lemma adj_left (j : Fin n) :
    (oddLinkedDoubleStar n m p).Adj (.inl ⟨0, by omega⟩) (.inr (.inl j)) := by
  simp [oddLinkedDoubleStar, SimpleGraph.fromRel_adj]


lemma adj_right (j : Fin m) :
    (oddLinkedDoubleStar n m p).Adj (.inl ⟨2 * p, by omega⟩) (.inr (.inr j)) := by
  simp [oddLinkedDoubleStar, SimpleGraph.fromRel_adj]
  rfl

end

lemma red_case (n m p N a : ℕ) (f : Copy (oddLinkedDoubleStar n m p) (sideGraph N a)) :
    2 * p + 1 + (n + m) ≤ a ∨ 2 * p + 1 + (n + m) ≤ N - a := by
  set s : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) → Prop := fun v => (f v).val < a with hs
  have hadj : ∀ u v, (oddLinkedDoubleStar n m p).Adj u v → (s u ↔ s v) := by
    intro u v h
    have h' : (sideGraph N a).Adj (f.toHom u) (f.toHom v) := f.toHom.map_adj h
    rw [sideGraph_adj] at h'
    exact h'.2
  have hpath : ∀ i (hi : i < 2 * p + 1), (s (.inl ⟨i, hi⟩) ↔ s (.inl ⟨0, by omega⟩)) := by
    intro i
    induction i with
    | zero => intro _; exact Iff.rfl
    | succ i ih =>
      intro hi
      exact (hadj _ _ (adj_path n m p i hi)).symm.trans (ih (by omega))
  have hall : ∀ v, (s v ↔ s (.inl ⟨0, by omega⟩)) := by
    intro v
    rcases v with ⟨i, hi⟩ | (j | j)
    · exact hpath i hi
    · exact (hadj _ _ (adj_left n m p j)).symm
    · exact (hadj _ _ (adj_right n m p j)).symm.trans (hpath _ _)
  have hcard : Fintype.card (Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m)) = 2 * p + 1 + (n + m) := by
    simp
  by_cases h0 : s (.inl ⟨0, by omega⟩)
  · left
    rw [← hcard]
    exact card_lo (fun v => f v) f.injective (fun v => (hall v).2 h0)
  · right
    rw [← hcard]
    exact card_hi (fun v => f v) f.injective (fun v => fun h => h0 ((hall v).1 h))

lemma blue_case (n m p N a : ℕ) (f : Copy (oddLinkedDoubleStar n m p) (sideGraph N a)ᶜ) :
    (p + 1 ≤ a ∧ n + m + p ≤ N - a) ∨ (p + 1 ≤ N - a ∧ n + m + p ≤ a) := by
  set s : Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) → Prop := fun v => (f v).val < a with hs
  have hadj : ∀ u v, (oddLinkedDoubleStar n m p).Adj u v → (s u ↔ ¬ s v) := by
    intro u v h
    have h' : (sideGraph N a)ᶜ.Adj (f.toHom u) (f.toHom v) := f.toHom.map_adj h
    rw [SimpleGraph.compl_adj] at h'
    rw [sideGraph_adj] at h'
    have hne := h'.1
    have := h'.2
    simp only [hs]
    tauto
  set z := s (.inl ⟨0, by omega⟩)
  have hpath : ∀ i (hi : i < 2 * p + 1), (s (.inl ⟨i, hi⟩) ↔ (z ↔ i % 2 = 0)) := by
    intro i
    induction i with
    | zero => intro _; simp [z]
    | succ i ih =>
      intro hi
      have h1 := hadj _ _ (adj_path n m p i hi)
      have h2 := ih (by omega)
      have : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
      rw [this]
      tauto
  have hleft : ∀ j, (s (.inr (.inl j)) ↔ ¬ z) := by
    intro j
    have := hadj _ _ (adj_left n m p j)
    tauto
  have hright : ∀ j, (s (.inr (.inr j)) ↔ ¬ z) := by
    intro j
    have h1 := hadj _ _ (adj_right n m p j)
    have h2 := hpath (2 * p) (by omega)
    have : 2 * p % 2 = 0 := by omega
    simp only [this, iff_true] at h2
    tauto
  -- evens and odds
  let ev : Fin (p + 1) → Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) :=
    fun i => .inl ⟨2 * i.val, by omega⟩
  have ev_inj : Function.Injective ev := by
    intro x y h
    simp only [ev, Sum.inl.injEq, Fin.mk.injEq] at h
    ext; omega
  let od : Fin p ⊕ (Fin n ⊕ Fin m) → Fin (2 * p + 1) ⊕ (Fin n ⊕ Fin m) :=
    Sum.elim (fun i => .inl ⟨2 * i.val + 1, by omega⟩) .inr
  have od_inj : Function.Injective od := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [od, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Fin.mk.injEq,
        reduceCtorEq, Sum.inr.injEq] at h
    · congr 1; ext; omega
    · rw [h]
  have hev : ∀ i, (s (ev i) ↔ z) := by
    intro i
    have := hpath (2 * i.val) (by omega)
    have h2 : 2 * i.val % 2 = 0 := by omega
    simp only [h2, iff_true] at this
    exact this
  have hod : ∀ x, (s (od x) ↔ ¬ z) := by
    intro x
    rcases x with i | (j | j)
    · have := hpath (2 * i.val + 1) (by omega)
      have h2 : ¬ (2 * i.val + 1) % 2 = 0 := by omega
      simp only [h2, iff_false] at this
      exact this
    · exact hleft j
    · exact hright j
  have c1 : Fintype.card (Fin (p + 1)) = p + 1 := by simp
  have c2 : Fintype.card (Fin p ⊕ (Fin n ⊕ Fin m)) = n + m + p := by simp; omega
  by_cases hz : z
  · left
    constructor
    · rw [← c1]
      exact card_lo (fun i => f (ev i)) (f.injective.comp ev_inj) (fun i => (hev i).2 hz)
    · rw [← c2]
      exact card_hi (fun i => f (od i)) (f.injective.comp od_inj)
        (fun i h => ((hod i).1 h) hz)
  · right
    constructor
    · rw [← c1]
      exact card_hi (fun i => f (ev i)) (f.injective.comp ev_inj)
        (fun i h => hz ((hev i).1 h))
    · rw [← c2]
      exact card_lo (fun i => f (od i)) (f.injective.comp od_inj) (fun i => (hod i).2 hz)

end RamseyOddSolB

open RamseyOddSolB in
theorem solution :
    ∀ n m p : ℕ, 2 ≤ n → 2 ≤ m → 2 ≤ p →
      max (2 * n + 2 * m + 2 * p - 1) (n + m + 3 * p + 1) ∈
        lowerBounds (ramseyOrders (oddLinkedDoubleStar n m p)) := by
  intro n m p hn hm hp N hN
  obtain ⟨hN0, hall⟩ := hN
  by_contra hlt
  push Not at hlt
  by_cases hcase : N ≤ 2 * (n + m + p - 1)
  · rcases hall (sideGraph N (N / 2)) with h | h
    · obtain ⟨f⟩ := h
      have := red_case n m p N (N / 2) f
      omega
    · obtain ⟨f⟩ := h
      have := blue_case n m p N (N / 2) f
      omega
  · rcases hall (sideGraph N p) with h | h
    · obtain ⟨f⟩ := h
      have := red_case n m p N p f
      omega
    · obtain ⟨f⟩ := h
      have := blue_case n m p N p f
      omega

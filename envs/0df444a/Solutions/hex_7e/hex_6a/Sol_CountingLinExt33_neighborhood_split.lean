-- Prove2me | solution 1 for CountingLinExt33.neighborhood_split
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:23:14.717579+00:00
-- url     : https://prove2.me/submissions/f8540cbc-0212-45b8-886a-798a9c4ad9da

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33 CountingLinExt33.Main

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) :
    (∀ v ∈ B, predecessors P B v ⊆ graphNeighbors (comparability P) B ∧
      successors P B v ⊆ graphNeighbors (comparability P) B) ∧
    lowerCore P B ∪ upperCore P B = graphNeighbors (comparability P) B ∧
    Disjoint (lowerCore P B) (upperCore P B) := by
  classical
  have pred {v x : Fin n} :
      x ∈ predecessors P B v ↔ x ∉ B ∧ P.lt x v := by
    simp [predecessors, core]
  have succ {v x : Fin n} :
      x ∈ successors P B v ↔ x ∉ B ∧ P.lt v x := by
    simp [successors, core]
  have neigh {x : Fin n} :
      x ∈ graphNeighbors (comparability P) B ↔
        ∃ v ∈ B, P.lt v x ∨ P.lt x v := by
    simp only [graphNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have lower {x : Fin n} :
      x ∈ lowerCore P B ↔ ∃ v ∈ B, x ∈ predecessors P B v := by
    rw [lowerCore, Finset.mem_biUnion]
  have upper {x : Fin n} :
      x ∈ upperCore P B ↔ ∃ v ∈ B, x ∈ successors P B v := by
    rw [upperCore, Finset.mem_biUnion]
  have each : ∀ v ∈ B, predecessors P B v ⊆ graphNeighbors (comparability P) B ∧
      successors P B v ⊆ graphNeighbors (comparability P) B := by
    intro v hv
    constructor
    · intro x hx
      exact neigh.mpr ⟨v, hv, Or.inr (pred.mp hx).2⟩
    · intro x hx
      exact neigh.mpr ⟨v, hv, Or.inl (succ.mp hx).2⟩
  refine ⟨each, ?_, ?_⟩
  · ext x
    rw [Finset.mem_union, lower, upper, neigh]
    constructor
    · rintro (⟨v, hv, hx⟩ | ⟨v, hv, hx⟩)
      · exact ⟨v, hv, Or.inr (pred.mp hx).2⟩
      · exact ⟨v, hv, Or.inl (succ.mp hx).2⟩
    · rintro ⟨v, hv, hvx | hxv⟩
      · have hxb : x ∉ B := fun hx => hB v hv x hx hvx
        exact Or.inr ⟨v, hv, succ.mpr ⟨hxb, hvx⟩⟩
      · have hxb : x ∉ B := fun hx => hB x hx v hv hxv
        exact Or.inl ⟨v, hv, pred.mpr ⟨hxb, hxv⟩⟩
  · rw [Finset.disjoint_left]
    intro x hxL hxU
    obtain ⟨v, hv, hxv⟩ := lower.mp hxL
    obtain ⟨u, hu, hux⟩ := upper.mp hxU
    exact hB u hu v hv (@lt_trans _ P.toPreorder u x v (succ.mp hux).2 (pred.mp hxv).2)

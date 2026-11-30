-- Prove2me | solution 1 for DensityHalesJewett.FiniteUnions.exists_translatedCube
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:18.281362+00:00
-- url     : https://prove2.me/submissions/edb3ba9d-1449-4977-87b8-b2cc0352c7ae

module
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Definitions.hex_fc.hex_23.Def_DensityHalesJewett_FiniteUnions

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.FiniteUnions
namespace DensityHalesJewett.FiniteUnions
theorem _root_.solution (C : Type*) [Finite C] (n : ℕ) :
    ∃ M : ℕ, ∀ d : Finset (Fin M) → C,
      ∃ (E : Finset (Fin M)) (G : Fin n → Finset (Fin M)),
        E.Nonempty ∧ (∀ i, (G i).Nonempty) ∧ (∀ i, Disjoint E (G i)) ∧
          (∀ i j, i ≠ j → Disjoint (G i) (G j)) ∧
          ∃ c, ∀ I : Finset (Fin n), d (E ∪ I.biUnion G) = c := by
  classical
  obtain ⟨M, hM⟩ := Combinatorics.Subspace.exists_mono_in_high_dimension_fin Bool C (Fin (n + 1))
  refine ⟨M, ?_⟩
  intro d
  obtain ⟨W, c, hc⟩ := hM fun x ↦ d {i | x i}
  set S : Finset (Fin M) := {i | W.idxFun i = Sum.inl true} with hS
  set X : Fin (n + 1) → Finset (Fin M) := fun j ↦ {i | W.idxFun i = Sum.inr j} with hX
  have hXne : ∀ j, (X j).Nonempty := by
    intro j
    obtain ⟨i, hi⟩ := W.proper j
    exact ⟨i, by simp [hX, hi]⟩
  have hXX : ∀ j j', j ≠ j' → Disjoint (X j) (X j') := by
    simp only [Finset.disjoint_left, hX, Finset.mem_filter, Finset.mem_univ, true_and]
    grind
  have hSX : ∀ j, Disjoint S (X j) := by
    simp only [Finset.disjoint_left, hS, hX, Finset.mem_filter, Finset.mem_univ, true_and]
    grind
  have key : ∀ J : Finset (Fin (n + 1)), d (S ∪ J.biUnion X) = c := by
    intro J
    rw [← hc fun j ↦ decide (j ∈ J)]
    congr 1
    ext i
    simp only [hS, hX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion]
    rw [Combinatorics.Subspace.coe_apply]
    cases h : W.idxFun i with
    | inl b => cases b <;> simp
    | inr j => simp
  refine ⟨S ∪ X 0, fun i ↦ X i.succ, (hXne 0).mono Finset.subset_union_right,
    fun i ↦ hXne _, ?_, fun i j hij ↦ hXX _ _ fun h ↦ hij (Fin.succ_injective _ h),
    c, ?_⟩
  · intro i
    exact Finset.disjoint_union_left.2 ⟨hSX _, hXX _ _ (Fin.succ_ne_zero i).symm⟩
  · intro I
    convert key (insert 0 (I.image Fin.succ)) using 2
    ext i
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image]
    grind
end DensityHalesJewett.FiniteUnions

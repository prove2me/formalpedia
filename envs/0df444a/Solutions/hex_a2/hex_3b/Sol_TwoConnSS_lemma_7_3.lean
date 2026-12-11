-- Prove2me | solution 1 for TwoConnSS.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:54:21.597624+00:00
-- url     : https://prove2.me/submissions/2256f718-304b-4038-aab2-6298d700a2c4

import Mathlib
import Definitions.hex_15.hex_dc.Def_TwoConnSS_HasThreeMatching

open TwoConnSS

set_option autoImplicit false

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (_h2 : IsTwoVC G)
    (hcut : ∀ u v, ¬ IsNontrivialTwoCut G u v) : HasThreeMatching G := by
  classical
  intro X hX hY
  -- A cover of the crossing edges by at most two vertices extends to a forbidden cut.
  have cover_card (C : Finset V)
      (hc : ∀ x ∈ X, ∀ y ∉ X, G.Adj x y → x ∈ C ∨ y ∈ C) : 3 ≤ C.card := by
    by_contra! hsmall
    have hV : X.card ≤ Fintype.card V := Finset.card_le_univ X
    obtain ⟨T, hCT, hT⟩ := Finset.exists_superset_card_eq (s := C) (n := 2)
      (by omega) (by omega)
    have hU := Finset.card_le_card_sdiff_add_card (s := X) (t := T)
    have hW := Finset.card_le_card_sdiff_add_card (s := Xᶜ) (t := T)
    have hpartition : IsSidePartition G T (X \ T) (Xᶜ \ T) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.disjoint_left, Finset.mem_sdiff]
        tauto
      · simp only [Finset.disjoint_left, Finset.mem_sdiff, Finset.mem_compl]
        tauto
      · simp only [Finset.disjoint_left, Finset.mem_sdiff, Finset.mem_compl]
        tauto
      · ext v
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_univ]
        tauto
      · intro x hx y hy hxy
        obtain ⟨hx, hxT⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hy, hyT⟩ := Finset.mem_sdiff.mp hy
        exact (hc x hx y (Finset.mem_compl.mp hy) hxy).elim
          (fun hxC => hxT (hCT hxC)) (fun hyC => hyT (hCT hyC))
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hT
    exact hcut u v ⟨huv, X \ {u, v}, Xᶜ \ {u, v}, hpartition, by omega, by omega⟩
  -- Add enough dummy neighbors to apply Hall, leaving at least three real matches.
  let D := Fin (X.card - 3)
  let r (x : X) (z : V ⊕ D) : Prop :=
    match z with
    | .inl y => y ∉ X ∧ G.Adj x y
    | .inr _ => True
  have hall (A : Finset X) : A.card ≤ (Finset.univ.filter fun z => ∃ a ∈ A, r a z).card := by
    by_cases hA : A.Nonempty
    · let U : Finset V := A.map ⟨Subtype.val, Subtype.val_injective⟩
      let N : Finset V := Finset.univ.filter fun y => y ∉ X ∧ ∃ a ∈ A, G.Adj a y
      have hU : U ⊆ X := by
        intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
        exact a.property
      have hcover : 3 ≤ ((X \ U) ∪ N).card := by
        apply cover_card
        intro x hx y hy hxy
        by_cases hxU : x ∈ U
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxU
          exact Or.inr (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hy, a, ha, hxy⟩))
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxU⟩))
      have hcards := Finset.card_sdiff_add_card_eq_card hU
      have hsum := Finset.card_union_le (X \ U) N
      have hUA : U.card = A.card := Finset.card_map _
      have heq : (Finset.univ.filter fun z => ∃ a ∈ A, r a z) = N.disjSum (Finset.univ : Finset D) := by
        ext z
        cases z with
        | inl y =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.inl_mem_disjSum, r, N]
          constructor
          · rintro ⟨a, ha, hy, hadj⟩
            exact ⟨hy, a, ha, hadj⟩
          · rintro ⟨hy, a, ha, hadj⟩
            exact ⟨a, ha, hy, hadj⟩
        | inr d =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.inr_mem_disjSum,
            r, and_true, iff_true]
          exact hA
      rw [heq, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hA]
  obtain ⟨f, hf, hrel⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  let B : Finset V := Finset.univ.filter fun y => ∃ a : X, f a = Sum.inl y
  have hsize : X.card ≤ B.card + (X.card - 3) := by
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset X))
      (t := B.disjSum (Finset.univ : Finset D)) f (by
        intro a _
        change f a ∈ B.disjSum Finset.univ
        cases ha : f a with
        | inl y =>
          exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha⟩)
        | inr d => simp) hf.injOn
    simpa [D] using h
  obtain ⟨S, hSB, hS⟩ := Finset.exists_subset_card_eq (s := B) (n := 3) (by omega)
  let b : Fin 3 → V := fun i => (S.equivFinOfCardEq hS).symm i
  have hb : Function.Injective b := Subtype.val_injective.comp (S.equivFinOfCardEq hS).symm.injective
  have hbB (i : Fin 3) : b i ∈ B := hSB ((S.equivFinOfCardEq hS).symm i).property
  choose a ha using fun i => (Finset.mem_filter.mp (hbB i)).2
  have hmatch (i : Fin 3) : b i ∉ X ∧ G.Adj (a i : V) (b i) := by
    have hi := hrel (a i)
    rw [ha i] at hi
    exact hi
  refine ⟨fun i => (a i : V), b, fun i => (a i).property, fun i => (hmatch i).1, ?_, hb,
    fun i => (hmatch i).2⟩
  intro i j hij
  have h := congrArg f (Subtype.ext hij : a i = a j)
  rw [ha i, ha j] at h
  exact hb (Sum.inl.inj h)

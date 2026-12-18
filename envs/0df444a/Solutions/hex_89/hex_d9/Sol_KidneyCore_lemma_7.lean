-- Prove2me | solution 1 for KidneyCore.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:59:14.312151+00:00
-- url     : https://prove2.me/submissions/6f94c199-46a7-41a1-90b3-38da76cfa94c

import Definitions.hex_ee.hex_7d.Def_KidneyCore_IsBinaryAssignmentValuation

open KidneyCore

theorem solution {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (edge : L → R → Prop) (q h : ℕ)
    (hL : Fintype.card L = q) (hR : Fintype.card R = q)
    (hrect : ¬ ∃ X : Finset L, ∃ Y : Finset R,
      h ≤ X.card ∧ h ≤ Y.card ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬ edge x y) :
    HasBipartiteMatchingSizeAtLeast edge (q - h) := by
  classical
  let t : L → Finset (R ⊕ Fin h) := fun x =>
    (Finset.univ.filter (edge x)).map Function.Embedding.inl ∪
      (Finset.univ : Finset (Fin h)).map Function.Embedding.inr
  have hall : ∀ s : Finset L, s.card ≤ (s.biUnion t).card := by
    intro s
    have hsub : (Finset.univ : Finset (Fin h)).map Function.Embedding.inr ⊆ s.biUnion t ∨ s = ∅ := by
      rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
      · exact Or.inr hs
      · left; intro z hz
        exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_union_right _ hz⟩
    rcases hsub with hsub | hs
    swap
    · subst hs; simp
    let N : Finset R := Finset.univ.filter fun y => ∃ x ∈ s, edge x y
    have hNsub : N.map Function.Embedding.inl ⊆ s.biUnion t := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hz
      obtain ⟨x, hx, hxy⟩ := (Finset.mem_filter.1 hy).2
      exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_union_left _
        (Finset.mem_map.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩, rfl⟩)⟩
    have hdisj : Disjoint (N.map Function.Embedding.inl)
        ((Finset.univ : Finset (Fin h)).map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.1 h1
      obtain ⟨_, _, h⟩ := Finset.mem_map.1 h2
      cases h
    have hcard : N.card + h ≤ (s.biUnion t).card := by
      have := Finset.card_le_card (Finset.union_subset hNsub hsub)
      rw [Finset.card_union_of_disjoint hdisj] at this
      simpa using this
    have hs_le : s.card ≤ q := hL ▸ Finset.card_le_univ s
    by_cases hsh : s.card ≤ h
    · omega
    · -- complement of N is small
      have hY : (Finset.univ \ N).card < h := by
        by_contra hY; push_neg at hY
        refine hrect ⟨s, Finset.univ \ N, by omega, hY, ?_⟩
        intro x hx y hy hxy
        exact (Finset.mem_sdiff.1 hy).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, hxy⟩)
      have : (Finset.univ \ N).card = q - N.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hR]
      have hN : N.card ≤ q := hR ▸ Finset.card_le_univ N
      omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let L' : Finset L := Finset.univ.filter fun x => (f x).isLeft
  have hL' : q - h ≤ L'.card := by
    have hc : (Finset.univ.filter fun x => ¬ (f x).isLeft).card ≤ h := by
      let g : {x // x ∈ Finset.univ.filter fun x => ¬ (f x).isLeft} → Fin h := fun x =>
        (f x.1).getRight (by
          have := (Finset.mem_filter.1 x.2).2
          cases hfx : f x.1 <;> simp_all)
      have hg : Function.Injective g := by
        intro a b hab
        apply Subtype.ext; apply hfinj
        have ha := (Finset.mem_filter.1 a.2).2
        have hb := (Finset.mem_filter.1 b.2).2
        simp only [g] at hab
        cases hfa : f a.1 <;> cases hfb : f b.1 <;> simp_all
      have := Fintype.card_le_of_injective g hg
      rwa [Fintype.card_coe, Fintype.card_fin] at this
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L))
      (fun x => (f x).isLeft)
    rw [Finset.card_univ, hL] at this
    show q - h ≤ (Finset.univ.filter fun x => (f x).isLeft).card
    omega
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hL'
  let e := S.equivFin
  have hleft : ∀ j : Fin (q - h), (f (e.symm (j.cast hScard.symm)).1).isLeft := fun j =>
    (Finset.mem_filter.1 (hS (e.symm (j.cast hScard.symm)).2)).2
  refine ⟨fun j => (e.symm (j.cast hScard.symm)).1,
    fun j => (f (e.symm (j.cast hScard.symm)).1).getLeft (hleft j), ?_, ?_, ?_⟩
  · intro a b hab
    have := e.symm.injective (Subtype.ext hab)
    exact Fin.cast_injective _ this
  · intro a b hab
    have h1 : f (e.symm (a.cast hScard.symm)).1 = f (e.symm (b.cast hScard.symm)).1 := by
      rw [← Sum.inl_getLeft _ (hleft a), ← Sum.inl_getLeft _ (hleft b)]
      exact congrArg Sum.inl hab
    have := e.symm.injective (Subtype.ext (hfinj h1))
    exact Fin.cast_injective _ this
  · intro j
    have hm := hft (e.symm (j.cast hScard.symm)).1
    rw [← Sum.inl_getLeft _ (hleft j)] at hm
    simp only [t, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hm
    rcases hm with ⟨r', hr', hrr⟩ | ⟨_, h'⟩
    · beta_reduce; rw [← Sum.inl_injective hrr]; exact hr'
    · cases h'

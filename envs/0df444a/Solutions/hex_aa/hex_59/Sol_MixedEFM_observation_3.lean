-- Prove2me | solution 1 for MixedEFM.observation_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:54:37.602014+00:00
-- url     : https://prove2.me/submissions/4c45cc92-a583-458c-856f-11f45dfd51a0

import Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output

open MixedEFM
noncomputable section

theorem solution {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (D : ExpansionInput Agent Item) (hD : CaseIIInput I D)
    (s : ExpansionState Agent Item D) (F : CoverMatching D.k Agent)
    (hout : Algorithm7Output I D s F) :
    ∀ r q, I.utility r (s.bundle D q) < 0 := by
  classical
  obtain ⟨input, out, _, _, _, h6, hne, _, _, hch, hP⟩ := hD
  have hs : ∀ q, s.attached q ⊆ D.P := by
    have inv : (∀ q, s.attached q ⊆ D.P) ∧ s.residual ⊆ D.P := by
      have hr := hout.1
      clear hout
      induction hr with
      | refl => exact ⟨fun _ => Finset.empty_subset _, Finset.Subset.refl _⟩
      | @tail a b _ hstep ih =>
        obtain ⟨G,p,_,_,_,hat,hres⟩ := hstep
        constructor
        · intro q
          rw [hat]
          by_cases hq : q = p
          · subst q; rw [Function.update_self]
            exact Finset.union_subset (ih.1 p) ((Finset.filter_subset _ _).trans ih.2)
          · rw [Function.update_of_ne hq]; exact ih.1 q
        · rw [hres]; exact (Finset.sdiff_subset).trans ih.2
    exact inv.1
  intro r q
  let X := out.looseGoods.filter fun g => {g} ∈ s.attached q
  let B := out.blocks ∩ s.attached q
  have heq : subUnion X B = (s.attached q).biUnion id := by
    ext g
    simp only [subUnion, X, B, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_inter, id_eq]
    constructor
    · rintro (⟨_, hg⟩ | ⟨S,⟨_,hS⟩,hg⟩)
      · exact ⟨{g}, hg, Finset.mem_singleton_self _⟩
      · exact ⟨S, hS, hg⟩
    · rintro ⟨S,hS,hg⟩
      have hm := hs q hS
      rw [hP] at hm
      rcases Finset.mem_union.mp hm with hB | hX
      · exact Or.inr ⟨S,⟨hB,hS⟩,hg⟩
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
        rw [Finset.mem_singleton.mp hg]
        exact Or.inl ⟨hx,hS⟩
  by_contra! hn
  refine h6.2.2 ⟨hne, r, D.chore q, hch q, X, Finset.filter_subset _ _, B,
    Finset.inter_subset_left, ?_⟩
  rw [heq]; exact hn

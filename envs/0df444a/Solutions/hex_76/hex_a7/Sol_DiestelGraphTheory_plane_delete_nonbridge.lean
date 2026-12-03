-- Prove2me | solution 1 for DiestelGraphTheory.plane_delete_nonbridge
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T22:44:19.016748+00:00
-- url     : https://prove2.me/submissions/b48f18a1-35e0-420c-929d-0dd74ee32b43

import Definitions.hex_63.hex_7f.Def_DiestelGraphTheory_PlaneGraph

open Set DiestelGraphTheory

set_option maxHeartbeats 1000000

private theorem arc_endpoint_order {P : Set (ℝ × ℝ)} {x y a b : ℝ × ℝ}
    (h : IsArcBetween P x y) (h' : IsArcBetween P a b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨_, f, hf, hfP, hf0, hf1⟩ := h
  obtain ⟨_, g, hg, hgP, hg0, hg1⟩ := h'
  let F := hf.toHomeomorph.trans (Homeomorph.setCongr hfP)
  let G := hg.toHomeomorph.trans (Homeomorph.setCongr hgP)
  let e := F.trans G.symm
  have he (t : unitInterval) : g (e t) = f t := by
    have ht : G (e t) = F t := G.apply_symm_apply (F t)
    exact congrArg Subtype.val ht
  rcases e.continuous.strictMono_of_inj_boundedOrder' e.injective with hm | hm
  · have h0 : e 0 = 0 := by
      obtain ⟨z, hz⟩ := e.surjective 0
      have hle : e 0 ≤ e z := hm.monotone (unitInterval.nonneg' (t := z))
      rw [hz] at hle
      exact le_antisymm hle unitInterval.nonneg'
    have h1 : e 1 = 1 := by
      obtain ⟨z, hz⟩ := e.surjective 1
      have hle : e z ≤ e 1 := hm.monotone (unitInterval.le_one' (t := z))
      rw [hz] at hle
      exact le_antisymm unitInterval.le_one' hle
    left
    exact ⟨by simpa only [h0, hf0, hg0] using (he 0).symm,
      by simpa only [h1, hf1, hg1] using (he 1).symm⟩
  · have h0 : e 0 = 1 := by
      obtain ⟨z, hz⟩ := e.surjective 1
      have hle : e z ≤ e 0 := hm.antitone (unitInterval.nonneg' (t := z))
      rw [hz] at hle
      exact le_antisymm unitInterval.le_one' hle
    have h1 : e 1 = 0 := by
      obtain ⟨z, hz⟩ := e.surjective 0
      have hle : e 1 ≤ e z := hm.antitone (unitInterval.le_one' (t := z))
      rw [hz] at hle
      exact le_antisymm hle unitInterval.nonneg'
    right
    exact ⟨by simpa only [h0, hf0, hg1] using (he 0).symm,
      by simpa only [h1, hf1, hg0] using (he 1).symm⟩

private theorem arc_ends_eq {P : Set (ℝ × ℝ)} {x y : ℝ × ℝ}
    (h : IsArcBetween P x y) : arcEnds P = {x, y} := by
  ext z
  change (∃ w, IsArcBetween P z w ∨ IsArcBetween P w z) ↔ z ∈ ({x, y} : Set (ℝ × ℝ))
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨w, hw | hw⟩
    · rcases arc_endpoint_order hw h with hxy | hyx
      exacts [Or.inl hxy.1, Or.inr hyx.1]
    · rcases arc_endpoint_order hw h with hxy | hyx
      exacts [Or.inr hxy.2, Or.inl hyx.2]
  · rintro (rfl | rfl)
    exacts [⟨y, Or.inl h⟩, ⟨x, Or.inr h⟩]

theorem solution (G : PlaneGraph) (x y : G.V) (e : Set (ℝ × ℝ))
    (he : e ∈ G.E) (hArc : IsArcBetween e x.val y.val)
    (hG : G.toSimpleGraph.Connected) (hNonbridge : ¬ G.toSimpleGraph.IsBridge s(x, y)) :
    ∃ H : PlaneGraph, H.V = G.V ∧ H.E = G.E \ {e} ∧
      H.toSimpleGraph.Connected ∧ Nat.card H.E + 1 = Nat.card G.E ∧
      H.pointSet = G.pointSet \ arcInterior e := by
  classical
  let H : PlaneGraph :=
    { G with
      E := G.E \ {e}
      E_finite := G.E_finite.subset sdiff_subset
      edge_isArc := fun f hf => G.edge_isArc f hf.1
      ends_injective := fun f hf g hg h => G.ends_injective f hf.1 g hg.1 h
      interior_disjoint_vertices := fun f hf => G.interior_disjoint_vertices f hf.1
      interior_disjoint_edges := fun f hf g hg h => G.interior_disjoint_edges f hf.1 g hg.1 h }
  refine ⟨H, rfl, rfl, ?_, Set.ncard_sdiff_singleton_add_one he G.E_finite, ?_⟩
  · have same_edge (f : Set (ℝ × ℝ)) (hf : f ∈ G.E) (a b : G.V)
        (h : IsArcBetween f a.val b.val) : f = e ↔ s(a, b) = s(x, y) := by
      constructor
      · rintro rfl
        apply Sym2.eq_iff.mpr
        rcases arc_endpoint_order h hArc with h' | h'
        · exact Or.inl ⟨Subtype.ext h'.1, Subtype.ext h'.2⟩
        · exact Or.inr ⟨Subtype.ext h'.1, Subtype.ext h'.2⟩
      · intro hab
        apply G.ends_injective f hf e he
        rw [arc_ends_eq h, arc_ends_eq hArc]
        rcases Sym2.eq_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]
        · rw [ha, hb, Set.pair_comm]
    have graph_eq : H.toSimpleGraph = G.toSimpleGraph.deleteEdges {s(x, y)} := by
      ext a b
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      change (a ≠ b ∧ ((∃ f ∈ G.E \ {e}, IsArcBetween f a.val b.val) ∨
          ∃ f ∈ G.E \ {e}, IsArcBetween f b.val a.val)) ↔
        (a ≠ b ∧ ((∃ f ∈ G.E, IsArcBetween f a.val b.val) ∨
          ∃ f ∈ G.E, IsArcBetween f b.val a.val)) ∧ s(a, b) ≠ s(x, y)
      have swap : s(a, b) = s(b, a) := Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
      constructor
      · rintro ⟨hab, ⟨f, hf, h⟩ | ⟨f, hf, h⟩⟩
        · exact ⟨⟨hab, Or.inl ⟨f, hf.1, h⟩⟩, fun h' => hf.2 ((same_edge f hf.1 a b h).mpr h')⟩
        · exact ⟨⟨hab, Or.inr ⟨f, hf.1, h⟩⟩,
            fun h' => hf.2 ((same_edge f hf.1 b a h).mpr (swap.symm.trans h'))⟩
      · rintro ⟨⟨hab, ⟨f, hf, h⟩ | ⟨f, hf, h⟩⟩, hne⟩
        · exact ⟨hab, Or.inl ⟨f, ⟨hf, fun hef => hne ((same_edge f hf a b h).mp hef)⟩, h⟩⟩
        · exact ⟨hab, Or.inr ⟨f, ⟨hf, fun hef => hne (swap.trans ((same_edge f hf b a h).mp hef))⟩, h⟩⟩
    rw [graph_eq]
    exact hG.connected_delete_edge_of_not_isBridge hNonbridge
  · ext z
    simp only [PlaneGraph.pointSet, H, Set.mem_sdiff, Set.mem_union, Set.mem_sUnion,
      Set.mem_singleton_iff]
    constructor
    · rintro (hz | ⟨f, hf, hz⟩)
      · exact ⟨Or.inl hz, fun hi => Set.disjoint_left.mp (G.interior_disjoint_vertices e he) hi hz⟩
      · exact ⟨Or.inr ⟨f, hf.1, hz⟩, fun hi =>
          Set.disjoint_left.mp (G.interior_disjoint_edges e he f hf.1 (Ne.symm hf.2)) hi hz⟩
    · rintro ⟨hz | ⟨f, hf, hz⟩, hi⟩
      · exact Or.inl hz
      · by_cases hfe : f = e
        · subst f
          have hEnd : z ∈ arcEnds e := by
            by_contra h
            exact hi ⟨hz, h⟩
          rw [arc_ends_eq hArc] at hEnd
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hEnd
          rcases hEnd with rfl | rfl
          · exact Or.inl x.property
          · exact Or.inl y.property
        · exact Or.inr ⟨f, ⟨hf, hfe⟩, hz⟩

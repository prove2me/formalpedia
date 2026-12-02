-- Prove2me | solution 1 for IncApproxVC.Oblivious.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:58:50.358465+00:00
-- url     : https://prove2.me/submissions/51b09746-5f3b-4015-8a8a-37795684ce82

import Definitions.hex_e1.hex_55.Def_IncApproxVC_Oblivious_Digraph
import Definitions.hex_f2.hex_b2.Def_IncApproxVC_Oblivious_VertexConnectivity
import Definitions.hex_eb.hex_a8.Def_IncApproxVC_Oblivious_Cuts
import Definitions.hex_b0.hex_89.Def_IncApproxVC_Oblivious_Flow

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious.Dev.Split

open IncApproxVC.Oblivious

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mem_split_edges (G : Digraph V) (x y : V × Bool) :
    (x, y) ∈ G.split.edges ↔
      (∃ v, x = Digraph.minus v ∧ y = Digraph.plus v) ∨
      ∃ u w, (u, w) ∈ G.edges ∧ x = Digraph.plus u ∧ y = Digraph.minus w := by
  unfold Digraph.split
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
    Prod.exists]
  constructor
  · rintro (⟨v, h1, h2⟩ | ⟨a, b, h, h1, h2⟩)
    · exact Or.inl ⟨v, h1.symm, h2.symm⟩
    · exact Or.inr ⟨a, b, h, h1.symm, h2.symm⟩
  · rintro (⟨v, h1, h2⟩ | ⟨a, b, h, h1, h2⟩)
    · exact Or.inl ⟨v, h1.symm, h2.symm⟩
    · exact Or.inr ⟨a, b, h, h1.symm, h2.symm⟩

end IncApproxVC.Oblivious.Dev.Split
end

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious.Dev.Core67

open IncApproxVC.Oblivious IncApproxVC.Oblivious.Dev.Split

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem mem_outBoundary_split (G : Digraph V) (S' : Finset (V × Bool)) (x y : V × Bool) :
    (x, y) ∈ G.split.outBoundary S' ↔ (x, y) ∈ G.split.edges ∧ x ∈ S' ∧ y ∉ S' := by
  simp [Digraph.outBoundary, Digraph.edgesBetween]

theorem mem_outNbhd (G : Digraph V) (L : Finset V) (w : V) :
    w ∈ G.outNbhd L ↔ ∃ v ∈ L, (v, w) ∈ G.edges ∧ w ∉ L := by
  simp only [Digraph.outNbhd, Digraph.outBoundary, Digraph.edgesBetween, Finset.mem_image,
    Finset.mem_filter, Finset.mem_compl, Prod.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, h2, h1, h3⟩
  · rintro ⟨a, h2, h1, h3⟩; exact ⟨a, h1, h2, h3⟩

theorem core (G : Digraph V) (S' : Finset (V × Bool)) (L : Finset V) (t : Option V)
    (hL : ∀ v ∈ L, Digraph.plus v ∈ S')
    (ht1 : ∀ t', t = some t' → Digraph.minus t' ∉ S' ∧ t' ∉ G.outNbhd L)
    (hA3 : ∀ w ∈ G.outNbhd L, Digraph.minus w ∈ S' → Digraph.plus w ∈ S' →
      ∃ t', t = some t' ∧ (w, t') ∈ G.edges) :
    (G.outNbhd L).card ≤ (G.split.outBoundary S').card := by
  classical
  set N := G.outNbhd L
  rw [← Finset.card_filter_add_card_filter_not (s := N)
    (fun w => Digraph.minus w ∈ S' ∧ Digraph.plus w ∉ S')]
  rw [← Finset.card_filter_add_card_filter_not (s := G.split.outBoundary S')
    (fun e => e.1.2 = false)]
  apply add_le_add
  · refine Finset.card_le_card_of_surjOn (fun e => e.1.1) ?_
    intro w hw
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hw
    refine ⟨(Digraph.minus w, Digraph.plus w), ?_, rfl⟩
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    refine ⟨?_, rfl⟩
    rw [mem_outBoundary_split, mem_split_edges]
    exact ⟨Or.inl ⟨w, rfl, rfl⟩, hw.2.1, hw.2.2⟩
  · refine Finset.card_le_card_of_surjOn
      (fun e => if some e.2.1 = t then e.1.1 else e.2.1) ?_
    intro w hw
    simp only [Finset.coe_filter, Set.mem_setOf_eq, not_and, not_not] at hw
    obtain ⟨hwN, hw2⟩ := hw
    by_cases hm : Digraph.minus w ∈ S'
    · have hp : Digraph.plus w ∈ S' := hw2 hm
      obtain ⟨t', rfl, hwt⟩ := hA3 w hwN hm hp
      obtain ⟨hm1, hm2⟩ := ht1 t' rfl
      refine ⟨(Digraph.plus w, Digraph.minus t'), ?_, ?_⟩
      · simp only [Finset.coe_filter, Set.mem_setOf_eq]
        refine ⟨?_, by simp [Digraph.plus]⟩
        rw [mem_outBoundary_split, mem_split_edges]
        exact ⟨Or.inr ⟨w, t', hwt, rfl, rfl⟩, hp, hm1⟩
      · simp [Digraph.plus, Digraph.minus]
    · obtain ⟨v, hv, hvw, hwL⟩ := (mem_outNbhd G L w).1 hwN
      refine ⟨(Digraph.plus v, Digraph.minus w), ?_, ?_⟩
      · simp only [Finset.coe_filter, Set.mem_setOf_eq]
        refine ⟨?_, by simp [Digraph.plus]⟩
        rw [mem_outBoundary_split, mem_split_edges]
        exact ⟨Or.inr ⟨v, w, hvw, rfl, rfl⟩, hL v hv, hm⟩
      · have : ¬ some w = t := by
          intro h
          exact (ht1 w h.symm).2 hwN
        simp [Digraph.minus, this]

end IncApproxVC.Oblivious.Dev.Core67
end

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious.Dev.L65

open IncApproxVC.Oblivious IncApproxVC.Oblivious.Dev.Split

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem mem_Sp (L S : Finset V) (x : V × Bool) :
    x ∈ L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus ↔
      (x.2 = false ∧ (x.1 ∈ L ∨ x.1 ∈ S)) ∨ (x.2 = true ∧ x.1 ∈ L) := by
  obtain ⟨v, b⟩ := x
  cases b <;> simp [Digraph.minus, Digraph.plus, Prod.ext_iff]

theorem mem_Tp (R S : Finset V) (x : V × Bool) :
    x ∈ R.image Digraph.minus ∪ R.image Digraph.plus ∪ S.image Digraph.plus ↔
      (x.2 = false ∧ x.1 ∈ R) ∨ (x.2 = true ∧ (x.1 ∈ R ∨ x.1 ∈ S)) := by
  obtain ⟨v, b⟩ := x
  cases b <;> simp [Digraph.minus, Digraph.plus, Prod.ext_iff]

theorem isCut (L S R : Finset V) (h : Digraph.IsPartition3 L S R) (hL : L.Nonempty)
    (hR : R.Nonempty) :
    Digraph.IsEdgeCut (L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus)
          (R.image Digraph.minus ∪ R.image Digraph.plus ∪ S.image Digraph.plus) := by
  obtain ⟨hu, hLS, hLR, hSR⟩ := h
  have hmem : ∀ v, v ∈ L ∨ v ∈ S ∨ v ∈ R := by
    intro v
    have : v ∈ L ∪ S ∪ R := by rw [hu]; exact Finset.mem_univ v
    simpa [or_assoc] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨v, b⟩
    rw [Finset.mem_union, mem_Sp, mem_Tp]
    simp only [Finset.mem_univ, iff_true]
    rcases hmem v with h | h | h <;> cases b <;> simp [h]
  · rw [Finset.disjoint_left]
    rintro ⟨v, b⟩ h1 h2
    rw [mem_Sp] at h1; rw [mem_Tp] at h2
    simp only at h1 h2
    have a1 := Finset.disjoint_left.1 hLR
    have a2 := Finset.disjoint_left.1 hLS
    have a3 := Finset.disjoint_left.1 hSR
    cases b <;> simp at h1 h2
    · rcases h1 with h1 | h1 <;> [exact a1 h1 h2; exact a3 h1 h2]
    · exact a1 h1 (by tauto)
  · obtain ⟨v, hv⟩ := hL
    exact ⟨Digraph.plus v, by rw [mem_Sp]; simp [Digraph.plus, hv]⟩
  · obtain ⟨v, hv⟩ := hR
    exact ⟨Digraph.minus v, by rw [mem_Tp]; simp [Digraph.minus, hv]⟩

theorem boundary_eq (G : Digraph V) (L S R : Finset V) (h : Digraph.IsPartition3 L S R)
    (hLR : G.edgesBetween L R = ∅) :
    G.split.outBoundary (L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus) =
      S.image (fun v => (Digraph.minus v, Digraph.plus v)) := by
  obtain ⟨hu, hLS, hLR', hSR⟩ := h
  have hmem : ∀ v, v ∈ L ∨ v ∈ S ∨ v ∈ R := by
    intro v
    have : v ∈ L ∪ S ∪ R := by rw [hu]; exact Finset.mem_univ v
    simpa [or_assoc] using this
  have a1 := Finset.disjoint_left.1 hLR'
  have a2 := Finset.disjoint_left.1 hLS
  have a3 := Finset.disjoint_left.1 hSR
  have e0 : ∀ u w, (u, w) ∈ G.edges → u ∈ L → w ∉ R := by
    intro u w hh hu hw
    have : (u, w) ∈ G.edgesBetween L R := by simp [Digraph.edgesBetween, hh, hu, hw]
    rw [hLR] at this; simp at this
  ext ⟨x, y⟩
  simp only [Digraph.outBoundary, Digraph.edgesBetween, Finset.mem_filter, Finset.mem_compl,
    mem_split_edges, mem_Sp, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨h | ⟨u, w, hh, h1, h2⟩, h3, h4⟩
    · obtain ⟨v, h1, h2⟩ := h
      subst h1; subst h2
      refine ⟨v, ?_, rfl, rfl⟩
      simp [Digraph.minus, Digraph.plus] at h3 h4
      exact h3.resolve_left h4
    · subst h1; subst h2
      simp [Digraph.plus, Digraph.minus] at h3 h4
      exfalso
      rcases hmem w with hw | hw | hw
      · exact h4.1 hw
      · exact h4.2 hw
      · exact e0 u w hh h3 hw
  · rintro ⟨v, hv, h1, h2⟩
    subst h1; subst h2
    refine ⟨Or.inl ⟨v, rfl, rfl⟩, ?_, ?_⟩
    · simp [Digraph.minus, hv]
    · simp [Digraph.plus]
      exact fun h => a2 h hv

end IncApproxVC.Oblivious.Dev.L65

namespace IncApproxVC.Oblivious

end IncApproxVC.Oblivious
end

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious.Dev.L51

open IncApproxVC.Oblivious

end IncApproxVC.Oblivious.Dev.L51

namespace IncApproxVC.Oblivious

end IncApproxVC.Oblivious
end

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious.Dev.L67

open IncApproxVC.Oblivious IncApproxVC.Oblivious.Dev.Split IncApproxVC.Oblivious.Dev.Core67

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem triple (G : Digraph V) (L : Finset V) :
    Digraph.IsPartition3 L (G.outNbhd L) (Finset.univ \ (L ∪ G.outNbhd L)) ∧
      G.edgesBetween L (Finset.univ \ (L ∪ G.outNbhd L)) = ∅ := by
  have hdisj : Disjoint L (G.outNbhd L) := by
    rw [Finset.disjoint_left]
    intro w hw hw2
    obtain ⟨v, _, _, h⟩ := (mem_outNbhd G L w).1 hw2
    exact h hw
  refine ⟨⟨?_, hdisj, ?_, ?_⟩, ?_⟩
  · rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  · rw [Finset.disjoint_left]
    intro w hw hw2
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and] at hw2
    exact hw2 (Or.inl hw)
  · rw [Finset.disjoint_left]
    intro w hw hw2
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and] at hw2
    exact hw2 (Or.inr hw)
  · ext ⟨u, w⟩
    simp only [Digraph.edgesBetween, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_univ, true_and, not_or, Finset.notMem_empty, iff_false]
    rintro ⟨hh, hu, ⟨hw1, hw2⟩⟩
    exact hw2 ((mem_outNbhd G L w).2 ⟨u, hu, hh, hw1⟩)

end IncApproxVC.Oblivious.Dev.L67

namespace IncApproxVC.Oblivious

end IncApproxVC.Oblivious
end

section
set_option autoImplicit false

namespace IncApproxVC.Oblivious

open Dev.L67 Dev.Core67 Dev.Split Dev.L65 in
theorem chk_lemma_6_4 {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (hG : G.Loopless)
    (s t : V) (hst : t ∉ G.closedOutNbhd {s}) :
    (∀ L S R : Finset V, G.IsSeparationTriple L S R → s ∈ L → t ∈ R →
        Digraph.IsEdgeCut (L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus)
            (R.image Digraph.minus ∪ R.image Digraph.plus ∪ S.image Digraph.plus) ∧
          Digraph.plus s ∈
            L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus ∧
          Digraph.minus t ∈
            R.image Digraph.minus ∪ R.image Digraph.plus ∪ S.image Digraph.plus ∧
          (G.split.outBoundary
            (L.image Digraph.minus ∪ L.image Digraph.plus ∪ S.image Digraph.minus)).card =
            S.card) ∧
      (∀ S' T' : Finset (V × Bool), Digraph.IsEdgeCut S' T' → Digraph.plus s ∈ S' →
        Digraph.minus t ∈ T' →
        G.IsSeparationTriple
            (insert s (Finset.univ.filter fun v => Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') \
              G.inNbhd {t})
            (G.outNbhd (insert s (Finset.univ.filter fun v =>
              Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') \ G.inNbhd {t}))
            (Finset.univ \
              ((insert s (Finset.univ.filter fun v =>
                  Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') \ G.inNbhd {t}) ∪
                G.outNbhd (insert s (Finset.univ.filter fun v =>
                  Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') \ G.inNbhd {t}))) ∧
          s ∈ insert s (Finset.univ.filter fun v =>
            Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') \ G.inNbhd {t} ∧
          t ∈ Finset.univ \
              ((insert s (Finset.univ.filter fun v =>
                  Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') \ G.inNbhd {t}) ∪
                G.outNbhd (insert s (Finset.univ.filter fun v =>
                  Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') \ G.inNbhd {t})) ∧
          (G.outNbhd (insert s (Finset.univ.filter fun v =>
              Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') \ G.inNbhd {t})).card ≤
            (G.split.outBoundary S').card) := by
  have mem_inNbhd : ∀ u, u ∈ G.inNbhd {t} ↔ u ≠ t ∧ (u, t) ∈ G.edges := by
    intro u
    simp only [Digraph.inNbhd, Digraph.inBoundary, Digraph.edgesBetween, Finset.mem_image,
      Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton, Prod.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨a, ⟨h1, h2, h3⟩⟩; subst h3; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨t, h2, h1, rfl⟩
  refine ⟨?_, ?_⟩
  · intro L S R hsep hs ht
    obtain ⟨hp, hL, hR, hLR⟩ := hsep
    refine ⟨isCut L S R hp hL hR, ?_, ?_, ?_⟩
    · rw [mem_Sp]; simp [Digraph.plus, hs]
    · rw [mem_Tp]; simp [Digraph.minus, ht]
    · rw [boundary_eq G L S R hp hLR, Finset.card_image_of_injective]
      intro a b h; simpa [Digraph.minus] using congrArg Prod.fst h
  · intro S' T' hcut hs ht
    set L := insert s (Finset.univ.filter fun v => Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') \
      G.inNbhd {t} with hLdef
    have hmt : Digraph.minus t ∉ S' := fun h =>
      Finset.disjoint_left.1 hcut.2.1 h ht
    have hsne : s ∉ G.inNbhd {t} := by
      intro h
      rw [mem_inNbhd] at h
      apply hst
      simp only [Digraph.closedOutNbhd, Finset.mem_union, Finset.mem_singleton]
      right
      exact (mem_outNbhd G {s} t).2 ⟨s, Finset.mem_singleton_self _, h.2, by
        simpa using fun h' : t = s => h.1 h'.symm⟩
    have hsL : s ∈ L := by
      rw [hLdef, Finset.mem_sdiff]; exact ⟨Finset.mem_insert_self _ _, hsne⟩
    have hLp : ∀ v ∈ L, Digraph.plus v ∈ S' := by
      intro v hv
      rw [hLdef, Finset.mem_sdiff, Finset.mem_insert] at hv
      rcases hv.1 with rfl | hv'
      · exact hs
      · simpa using (Finset.mem_filter.1 hv').2.2
    have htN : t ∉ G.outNbhd L := by
      intro h
      obtain ⟨v, hv, hvt, _⟩ := (mem_outNbhd G L t).1 h
      have hvL := hv
      rw [hLdef, Finset.mem_sdiff] at hvL
      apply hvL.2
      rw [mem_inNbhd]
      refine ⟨?_, hvt⟩
      intro hvt'; subst hvt'; exact hG _ hvt rfl
    have htL : t ∉ L := by
      intro h
      have := hLp t h
      -- plus t ∈ S' and t ∈ L; t ∉ filter unless minus t ∈ S'
      rw [hLdef, Finset.mem_sdiff, Finset.mem_insert] at h
      rcases h.1 with rfl | h'
      · exact hst (by simp [Digraph.closedOutNbhd])
      · exact hmt (Finset.mem_filter.1 h').2.1
    obtain ⟨hp, he⟩ := triple G L
    refine ⟨⟨hp, ?_, ?_, he⟩, hsL, ?_, ?_⟩
    · exact ⟨s, hsL⟩
    · exact ⟨t, by simp [htL, htN]⟩
    · simp [htL, htN]
    · refine core G S' L (some t) hLp (fun t' h => ?_) ?_
      · cases h; exact ⟨hmt, htN⟩
      · intro w hw hm hp'
        refine ⟨t, rfl, ?_⟩
        have hwL : w ∉ L := by
          intro h; obtain ⟨v, _, _, h'⟩ := (mem_outNbhd G L w).1 hw; exact h' h
        have : w ∈ G.inNbhd {t} := by
          by_contra hn
          apply hwL
          rw [hLdef, Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨Or.inr (by simp [hm, hp']), hn⟩
        exact ((mem_inNbhd w).1 this).2

end IncApproxVC.Oblivious
end

theorem solution : type_of% @IncApproxVC.Oblivious.chk_lemma_6_4 := @IncApproxVC.Oblivious.chk_lemma_6_4

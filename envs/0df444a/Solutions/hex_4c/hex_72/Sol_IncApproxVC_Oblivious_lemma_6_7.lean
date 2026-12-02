-- Prove2me | solution 1 for IncApproxVC.Oblivious.lemma_6_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:58:50.28245+00:00
-- url     : https://prove2.me/submissions/d7349af2-66d0-488f-a0e9-8b550633572b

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

theorem outDeg_split_plus (G : Digraph V) (hG : G.Loopless) (v : V) :
    G.split.outDeg (Digraph.plus v) = G.outDeg v := by
  unfold Digraph.outDeg
  have : G.split.outBoundary {Digraph.plus v} =
      (G.outBoundary {v}).image (fun e => (Digraph.plus e.1, Digraph.minus e.2)) := by
    ext ⟨x, y⟩
    simp only [Digraph.outBoundary, Digraph.edgesBetween, Finset.mem_filter, Finset.mem_singleton,
      Finset.mem_compl, mem_split_edges, Finset.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h | ⟨u, w, hh, h1, h2⟩, h3, h4⟩
      · obtain ⟨a, h1, h2⟩ := h
        exfalso; subst h3; simp [Digraph.minus, Digraph.plus] at h1
      · subst h3
        refine ⟨u, w, ⟨hh, ?_, ?_⟩, ?_, h2.symm⟩
        · exact (by simpa [Digraph.plus] using h1 : v = u).symm
        · intro hw
          have hu : v = u := by simpa [Digraph.plus] using h1
          have hw' : w = v := by simpa using hw
          exact hG _ hh (hu.symm.trans hw'.symm)
        · exact h1.symm
    · rintro ⟨a, b, ⟨hh, h1, h2⟩, h3, h4⟩
      subst h3; subst h4
      refine ⟨Or.inr ⟨a, b, hh, rfl, rfl⟩, by simp [h1], ?_⟩
      simp [Digraph.plus, Digraph.minus]
  rw [this, Finset.card_image_of_injective]
  intro a b h
  simp [Digraph.plus, Digraph.minus, Prod.ext_iff] at h
  exact Prod.ext h.1 h.2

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

theorem plus_inj : Function.Injective (Digraph.plus : V → V × Bool) := by
  intro a b h; simpa [Digraph.plus] using h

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

open Dev.L67 Dev.Core67 Dev.Split Dev.L65 in
theorem chk_lemma_6_7 {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) (hG : G.Loopless)
    (s : V) (S' T' : Finset (V × Bool)) (hcut : Digraph.IsEdgeCut S' T')
    (hs : Digraph.plus s ∈ S') :
    Digraph.IsPartition3
        ((Finset.univ.filter fun v => Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') ∪ {s})
        (G.outNbhd ((Finset.univ.filter fun v =>
          Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') ∪ {s}))
        (Finset.univ \ (((Finset.univ.filter fun v =>
            Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') ∪ {s}) ∪
          G.outNbhd ((Finset.univ.filter fun v =>
            Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') ∪ {s}))) ∧
      s ∈ (Finset.univ.filter fun v => Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') ∪ {s} ∧
      G.edgesBetween
          ((Finset.univ.filter fun v => Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') ∪ {s})
          (Finset.univ \ (((Finset.univ.filter fun v =>
              Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') ∪ {s}) ∪
            G.outNbhd ((Finset.univ.filter fun v =>
              Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') ∪ {s}))) = ∅ ∧
      (G.outNbhd ((Finset.univ.filter fun v =>
          Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') ∪ {s})).card ≤
        (G.split.outBoundary S').card ∧
      G.vol ((Finset.univ.filter fun v => Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') ∪ {s}) ≤
        G.split.vol S' := by
  set L := (Finset.univ.filter fun v => Digraph.minus v ∈ S' ∧ Digraph.plus v ∈ S') ∪ {s} with hLdef
  have hLp : ∀ v ∈ L, Digraph.plus v ∈ S' := by
    intro v hv
    rw [hLdef, Finset.mem_union] at hv
    rcases hv with hv | hv
    · simpa using (Finset.mem_filter.1 hv).2.2
    · rw [Finset.mem_singleton] at hv; subst hv; exact hs
  obtain ⟨hp, he⟩ := triple G L
  refine ⟨hp, by simp [hLdef], he, ?_, ?_⟩
  · refine core G S' L none hLp (by simp) ?_
    intro w hw hm hp'
    exfalso
    obtain ⟨v, _, _, h⟩ := (mem_outNbhd G L w).1 hw
    exact h (by rw [hLdef]; exact Finset.mem_union_left _ (by simp [hm, hp']))
  · unfold Digraph.vol
    calc ∑ v ∈ L, G.outDeg v = ∑ x ∈ L.image Digraph.plus, G.split.outDeg x := by
          rw [Finset.sum_image (fun a _ b _ h => plus_inj h)]
          exact Finset.sum_congr rfl fun v _ => (outDeg_split_plus G hG v).symm
      _ ≤ ∑ x ∈ S', G.split.outDeg x := by
          apply Finset.sum_le_sum_of_subset
          intro x hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
          exact hLp v hv

end IncApproxVC.Oblivious
end

theorem solution : type_of% @IncApproxVC.Oblivious.chk_lemma_6_7 := @IncApproxVC.Oblivious.chk_lemma_6_7

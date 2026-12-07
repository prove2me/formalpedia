-- Prove2me | solution 1 for ClawFreeChoosable.lemma_7_3_simplicial_cliques
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T11:30:10.427104+00:00
-- url     : https://prove2.me/submissions/8721eb67-608d-4a68-bbfe-c5772d0e5b88

import Mathlib
import Definitions.hex_7d.hex_12.Def_ListHadwiger
import Definitions.hex_28.hex_0e.Def_ClawFreeChoosable_IsClawFree
import Definitions.hex_c5.hex_a4.Def_ClawFreeChoosable_IsSimplicialClique
import Definitions.hex_9f.hex_e3.Def_ClawFreeChoosable_TrueTwins
import Definitions.hex_f1.hex_c2.Def_ClawFreeChoosable_extNbhd
import Definitions.hex_40.hex_4b.Def_ClawFreeChoosable_IsAttachable
import Definitions.hex_16.hex_f1.Def_ClawFreeChoosable_SatisfiesP
import Definitions.hex_3f.hex_aa.Def_ClawFreeChoosable_SatisfiesM
set_option autoImplicit false

namespace CF73
open ClawFreeChoosable

variable {V : Type} (G : SimpleGraph V) (S : Set V)

theorem s_adj_q (hS : IsSimplicialClique G S) {s q : V} (hs : s ∈ S) (hq : q ∈ extNbhd G S) :
    G.Adj s q := by
  obtain ⟨hqS, a, haS, haq⟩ := hq
  by_cases has : a = s
  · subst has; exact haq
  · have hsa : G.Adj a s := hS.1 haS hs has
    exact hS.2 a haS hsa haq (fun h => hqS (h ▸ hs))

theorem twins (hS : IsSimplicialClique G S) :
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → TrueTwins G u v := by
  intro u hu v hv huv
  have huv' : G.Adj u v := hS.1 hu hv huv
  refine ⟨huv', ?_⟩
  ext w
  simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
  constructor
  · rintro (rfl | h)
    · exact Or.inr huv'.symm
    · by_cases hwv : w = v
      · exact Or.inl hwv
      · exact Or.inr (hS.2 u hu huv' h (Ne.symm hwv))
  · rintro (rfl | h)
    · exact Or.inr huv'
    · by_cases hwu : w = u
      · exact Or.inl hwu
      · exact Or.inr (hS.2 v hv huv'.symm h (Ne.symm hwu))

theorem big_clique (hS : IsSimplicialClique G S) : G.IsClique (S ∪ extNbhd G S) := by
  intro x hx y hy hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hS.1 hx hy hxy
  · exact s_adj_q G S hS hx hy
  · exact (s_adj_q G S hS hy hx).symm
  · obtain ⟨hxS, a, haS, hax⟩ := hx
    have hay : G.Adj a y := s_adj_q G S hS haS hy
    exact hS.2 a haS hax hay hxy

end CF73

open Classical in
open ClawFreeChoosable in
theorem solution {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (hS : IsSimplicialClique G S) :
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → TrueTwins G u v) ∧ G.IsClique (S ∪ extNbhd G S) ∧
    (IsClawFree G →
      IsAttachable (G.induce Sᶜ) {x | x.1 ∈ extNbhd G S} ∧
      ∀ (k : ℕ) (α : Type) (ϕ : V → α) (L : V → Finset α),
        G.cliqueNum ≤ k → IsPInstance G k S ϕ L →
        IsMInstance (G.induce Sᶜ) k {x | x.1 ∈ extNbhd G S} S.ncard
            (fun x : (Sᶜ : Set V) =>
              if x.1 ∈ extNbhd G S then (L x.1).filter (fun c => c ∉ ϕ '' S) else L x.1) ∧
          (OAI.LinearListHadwiger.ListColorable (G.induce Sᶜ)
              (fun x : (Sᶜ : Set V) =>
                if x.1 ∈ extNbhd G S then (L x.1).filter (fun c => c ∉ ϕ '' S) else L x.1) ↔
            PColorable G S ϕ L)) := by
  classical
  have hcl := CF73.big_clique G S hS
  refine ⟨CF73.twins G S hS, hcl, fun hcf => ?_⟩
  have hatt : IsAttachable (G.induce Sᶜ) {x | x.1 ∈ extNbhd G S} := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      exact hcl (Or.inr hx) (Or.inr hy) (fun h => hxy (Subtype.ext h))
    · intro v hv x hx y hy hxy
      by_contra hn
      obtain ⟨hxN, hxQ⟩ := hx
      obtain ⟨hyN, hyQ⟩ := hy
      have hvx : G.Adj v.1 x.1 := hxN
      have hvy : G.Adj v.1 y.1 := hyN
      have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      have hn' : ¬ G.Adj x.1 y.1 := hn
      obtain ⟨_, s, hs, hsv⟩ := (hv : v.1 ∈ extNbhd G S)
      have hsx : ¬ G.Adj s x.1 := fun h => hxQ ⟨x.2, s, hs, h⟩
      have hsy : ¬ G.Adj s y.1 := fun h => hyQ ⟨y.2, s, hs, h⟩
      have hxs : x.1 ≠ s := fun h => x.2 (h ▸ hs)
      have hys : y.1 ≠ s := fun h => y.2 (h ▸ hs)
      exact hcf ⟨v.1, s, x.1, y.1, hsv.symm, hvx, hvy, Ne.symm hxs, Ne.symm hys, hxy',
        hsx, hsy, hn'⟩
  refine ⟨hatt, fun k α ϕ L hk hP => ⟨⟨hatt, ?_, ?_, ?_⟩, ?_⟩⟩
  · -- |Q| + |S| ≤ k
    have hQ : ({x | x.1 ∈ extNbhd G S} : Set (Sᶜ : Set V)).ncard = (extNbhd G S).ncard := by
      have := Set.ncard_image_of_injective ({x | x.1 ∈ extNbhd G S} : Set (Sᶜ : Set V))
        Subtype.val_injective
      rw [← this]
      congr 1
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨h.1, h⟩
    rw [hQ]
    have hdisj : Disjoint S (extNbhd G S) := Set.disjoint_left.2 (fun a ha hb => hb.1 ha)
    rw [add_comm, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    have := SimpleGraph.IsClique.card_le_cliqueNum (G := G) (t := (S ∪ extNbhd G S).toFinset)
      (tc := by simpa using hcl)
    rw [Set.ncard_eq_toFinset_card']
    omega
  · intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    simp only [if_pos hv]
    have hL : k ≤ (L v.1).card := hP.2.2 v.1 v.2
    have hsub : (L v.1).filter (fun c => c ∈ ϕ '' S) ⊆ (S.toFinset).image ϕ := by
      intro c hc
      obtain ⟨_, s, hs, rfl⟩ := Finset.mem_filter.1 hc
      exact Finset.mem_image.2 ⟨s, by simpa using hs, rfl⟩
    have h1 := Finset.card_le_card hsub
    have h2 : ((S.toFinset).image ϕ).card ≤ S.ncard := by
      rw [Set.ncard_eq_toFinset_card']; exact Finset.card_image_le
    have h3 := Finset.card_filter_add_card_filter_not (s := L v.1) (fun c => c ∈ ϕ '' S)
    omega
  · intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    simp only [if_neg hv]
    exact hP.2.2 v.1 v.2
  · constructor
    · rintro ⟨c, hcL, hcp⟩
      refine ⟨fun v => if h : v ∈ S then ϕ v else c ⟨v, h⟩, ?_, ?_, ?_⟩
      · intro u v huv
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp only [dif_pos hu, dif_pos hv]
          exact hP.2.1 u hu v hv huv
        · simp only [dif_pos hu, dif_neg hv]
          have hvQ : v ∈ extNbhd G S := ⟨hv, u, hu, huv⟩
          have := hcL ⟨v, hv⟩
          simp only [if_pos hvQ, Finset.mem_filter] at this
          intro he
          exact this.2 ⟨u, hu, he⟩
        · simp only [dif_neg hu, dif_pos hv]
          have huQ : u ∈ extNbhd G S := ⟨hu, v, hv, huv.symm⟩
          have := hcL ⟨u, hu⟩
          simp only [if_pos huQ, Finset.mem_filter] at this
          intro he
          exact this.2 ⟨v, hv, he.symm⟩
        · simp only [dif_neg hu, dif_neg hv]
          exact hcp (show (G.induce Sᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
      · intro s hs
        simp only [dif_pos hs]
      · intro v hv
        simp only [dif_neg hv]
        have := hcL ⟨v, hv⟩
        simp only at this
        split_ifs at this
        · exact (Finset.mem_filter.1 this).1
        · exact this
    · rintro ⟨f, hfp, hfS, hfL⟩
      refine ⟨fun x => f x.1, ?_, ?_⟩
      · intro x
        simp only
        split_ifs with hx
        · refine Finset.mem_filter.2 ⟨hfL x.1 x.2, ?_⟩
          rintro ⟨s, hs, he⟩
          have hadj : G.Adj s x.1 := CF73.s_adj_q G S hS hs hx
          exact hfp s x.1 hadj (by rw [hfS s hs, he])
        · exact hfL x.1 x.2
      · intro x y hxy
        exact hfp x.1 y.1 hxy

#print axioms solution

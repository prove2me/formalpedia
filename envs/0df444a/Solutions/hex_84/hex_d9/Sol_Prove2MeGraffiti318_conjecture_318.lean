-- Prove2me | solution 1 for Prove2MeGraffiti318.conjecture_318
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T19:18:12.258212+00:00
-- url     : https://prove2.me/submissions/ec0787a5-a14d-42df-b622-3c9519cca92d

import Definitions.hex_45.hex_ab.Def_Prove2MeGraffiti318
import Mathlib

namespace Graffiti318Sol

open Prove2MeGraffiti318 Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

open Classical in
/-- Two missing edges avoiding `v` coincide: otherwise the complement has at least
`r + 2` edges, while at most `r + 1` vertices lie at even distance from `v`. -/
lemma unique_missing (v : V) (hv : missingEdgeCount G ≤ evenDistanceCount G v)
    (x y x' y' : V) (hx : x ≠ v) (hy : y ≠ v) (hx' : x' ≠ v) (hy' : y' ≠ v)
    (hxy : x ≠ y) (hxy' : x' ≠ y') (h1 : ¬ G.Adj x y) (h2 : ¬ G.Adj x' y') :
    s(x, y) = s(x', y') := by
  by_contra hne
  set N := univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w) with hN
  have heven : evenDistanceCount G v ≤ N.card + 1 := by
    unfold evenDistanceCount
    calc (univ.filter (fun w => Even (G.dist v w))).card ≤ (insert v N).card := by
          apply card_le_card
          intro w hw
          rw [mem_filter] at hw
          rw [mem_insert, hN, mem_filter]
          by_cases hwv : w = v
          · left; exact hwv
          · right
            refine ⟨mem_univ _, hwv, fun hadj => ?_⟩
            have h1' := (SimpleGraph.dist_eq_one_iff_adj).2 hadj
            rw [h1'] at hw
            exact Nat.not_even_one hw.2
      _ ≤ N.card + 1 := card_insert_le _ _
  set T : Finset (Sym2 V) := insert s(x, y) (insert s(x', y') (N.image (fun w => s(v, w))))
    with hT
  have hTsub : (T : Set (Sym2 V)) ⊆ Gᶜ.edgeSet := by
    intro e he
    rw [hT] at he
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe] at he
    rcases he with rfl | rfl | ⟨w, hw, rfl⟩
    · rw [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]; exact ⟨hxy, h1⟩
    · rw [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]; exact ⟨hxy', h2⟩
    · rw [hN, mem_filter] at hw
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
      exact ⟨Ne.symm hw.2.1, hw.2.2⟩
  have hTcard : T.card = N.card + 2 := by
    have himg : (N.image (fun w => s(v, w))).card = N.card := by
      apply card_image_of_injective
      intro w w' h
      have h' := Sym2.congr_right.1 h
      exact h'
    have hnot1 : s(x', y') ∉ N.image (fun w => s(v, w)) := by
      intro h
      rw [mem_image] at h
      obtain ⟨w, _, hw⟩ := h
      have hm : v ∈ s(x', y') := hw ▸ Sym2.mem_mk_left v w
      rcases Sym2.mem_iff.1 hm with h | h
      · exact hx' h.symm
      · exact hy' h.symm
    have hnot2 : s(x, y) ∉ insert s(x', y') (N.image (fun w => s(v, w))) := by
      rw [mem_insert]
      rintro (h | h)
      · exact hne h
      · rw [mem_image] at h
        obtain ⟨w, _, hw⟩ := h
        have hm : v ∈ s(x, y) := hw ▸ Sym2.mem_mk_left v w
        rcases Sym2.mem_iff.1 hm with h | h
        · exact hx h.symm
        · exact hy h.symm
    rw [hT, card_insert_of_notMem hnot2, card_insert_of_notMem hnot1, himg]
  have hle : T.card ≤ missingEdgeCount G := by
    unfold missingEdgeCount
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hTsub (Set.toFinite _)
  omega

theorem main (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    (hbound : ∃ v : V, missingEdgeCount G ≤ evenDistanceCount G v) :
    (∀ D : Finset V, TotalDominates G D →
      ∃ a b : V, a ∈ D ∧ b ∈ D ∧ G.Adj a b ∧ TotalDominates G {a,b}) ∧
    (∀ D : Finset V, MinimalTotalDominates G D → D.card = 2) ∧
    sInf {n : ℕ | ∃ D : Finset V, TotalDominates G D ∧ D.card = n} = 2 := by
  obtain ⟨v, hv⟩ := hbound
  have U := unique_missing G v hv
  have part1 : ∀ D : Finset V, TotalDominates G D →
      ∃ a b : V, a ∈ D ∧ b ∈ D ∧ G.Adj a b ∧ TotalDominates G {a,b} := by
    intro D hD
    obtain ⟨a, haD, hva⟩ := hD v
    have hav : a ≠ v := fun h => G.loopless.irrefl v (h ▸ hva)
    by_cases hcase : ∃ b ∈ D, b ≠ v ∧ b ≠ a ∧ G.Adj a b
    · obtain ⟨b, hbD, hbv, hba, hab⟩ := hcase
      refine ⟨a, b, haD, hbD, hab, ?_⟩
      intro u
      by_cases huv : u = v
      · rw [huv]; exact ⟨a, by simp, hva⟩
      by_cases hua : u = a
      · rw [hua]; exact ⟨b, by simp, hab⟩
      by_cases hub : u = b
      · rw [hub]; exact ⟨a, by simp, hab.symm⟩
      by_cases hadj : G.Adj u a
      · exact ⟨a, by simp, hadj⟩
      by_cases hadj2 : G.Adj u b
      · exact ⟨b, by simp, hadj2⟩
      exfalso
      have heq := U u a u b huv hav huv hbv hua hub hadj hadj2
      rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hba h.symm
      · exact hub h
    · push Not at hcase
      obtain ⟨w, hwD, haw⟩ := hD a
      have hwv : w = v := by
        by_contra hwv
        have hwa : w ≠ a := fun h => G.loopless.irrefl a (h ▸ haw)
        exact hcase w hwD hwv hwa haw
      have hvD : v ∈ D := hwv ▸ hwD
      have hav' : G.Adj a v := hwv ▸ haw
      refine ⟨a, v, haD, hvD, hav', ?_⟩
      intro u
      by_cases huv : u = v
      · rw [huv]; exact ⟨a, by simp, hva⟩
      by_cases hua : u = a
      · rw [hua]; exact ⟨v, by simp, hav'⟩
      by_cases hadj : G.Adj u a
      · exact ⟨a, by simp, hadj⟩
      by_cases hadj2 : G.Adj u v
      · exact ⟨v, by simp, hadj2⟩
      exfalso
      obtain ⟨z, hzD, huz⟩ := hD u
      have hzv : z ≠ v := fun h => hadj2 (h ▸ huz)
      have hza : z ≠ a := fun h => hadj (h ▸ huz)
      have hnaz : ¬ G.Adj a z := hcase z hzD hzv hza
      have heq := U u a a z huv hav hav hzv hua (Ne.symm hza) hadj hnaz
      rcases Sym2.eq_iff.1 heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hua h
      · rw [h] at huz
        exact G.loopless.irrefl z huz
  have hpair : ∀ D : Finset V, ∀ a b : V, a ∈ D → b ∈ D → ({a, b} : Finset V) ⊆ D := by
    intro D a b ha hb x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have part2 : ∀ D : Finset V, MinimalTotalDominates G D → D.card = 2 := by
    rintro D ⟨hD, hmin⟩
    obtain ⟨a, b, haD, hbD, hab, hT⟩ := part1 D hD
    have hsub := hpair D a b haD hbD
    have heq : ({a, b} : Finset V) = D := by
      by_contra hne
      exact hmin _ (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩) hT
    rw [← heq, card_pair (G.ne_of_adj hab)]
  have hnoiso : ∀ u : V, ∃ w, G.Adj u w := by
    intro u
    obtain ⟨w, hw⟩ : ∃ w, w ≠ u := by
      by_contra h
      push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (h a).trans (h b).symm)
      omega
    obtain ⟨p⟩ := hconn.preconnected u w
    cases p with
    | nil => exact absurd rfl hw
    | cons h _ => exact ⟨_, h⟩
  have huniv : TotalDominates G univ := by
    intro u
    obtain ⟨w, hw⟩ := hnoiso u
    exact ⟨w, mem_univ _, hw⟩
  have hge : ∀ D, TotalDominates G D → 2 ≤ D.card := by
    intro D hD
    obtain ⟨a, b, haD, hbD, hab, _⟩ := part1 D hD
    have := card_le_card (hpair D a b haD hbD)
    rwa [card_pair (G.ne_of_adj hab)] at this
  have part3 : sInf {n : ℕ | ∃ D : Finset V, TotalDominates G D ∧ D.card = n} = 2 := by
    obtain ⟨a, b, -, -, hab, hT⟩ := part1 univ huniv
    apply le_antisymm
    · exact Nat.sInf_le ⟨{a, b}, hT, card_pair (G.ne_of_adj hab)⟩
    · apply le_csInf (⟨2, {a, b}, hT, card_pair (G.ne_of_adj hab)⟩ :
        Set.Nonempty {n : ℕ | ∃ D : Finset V, TotalDominates G D ∧ D.card = n})
      rintro n ⟨D, hD, rfl⟩
      exact hge D hD
  exact ⟨part1, part2, part3⟩

end Graffiti318Sol

open Prove2MeGraffiti318 in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (_hconnected : G.Connected) (_horder : 2 ≤ Fintype.card V)
    (_hbound : ∃ v : V, missingEdgeCount G ≤ evenDistanceCount G v) :
    (∀ D : Finset V, TotalDominates G D →
      ∃ a b : V, a ∈ D ∧ b ∈ D ∧ G.Adj a b ∧ TotalDominates G {a,b}) ∧
    (∀ D : Finset V, MinimalTotalDominates G D → D.card = 2) ∧
    sInf {n : ℕ | ∃ D : Finset V, TotalDominates G D ∧ D.card = n} = 2 :=
  Graffiti318Sol.main G _hconnected _horder _hbound

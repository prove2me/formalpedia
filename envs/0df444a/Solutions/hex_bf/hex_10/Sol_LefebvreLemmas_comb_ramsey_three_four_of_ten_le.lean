-- Prove2me | solution 1 for LefebvreLemmas.comb_ramsey_three_four_of_ten_le
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:37:21.339372+00:00
-- url     : https://prove2.me/submissions/701ec98f-48ef-4ada-a676-95bb46e8f973

import Mathlib

set_option autoImplicit false

/-- `H` has a triangle with all three vertices in `S`. -/
private def Tri {V : Type} (H : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, H.Adj a b ∧ H.Adj a c ∧ H.Adj b c

private lemma tri_of_three {V : Type} (H : SimpleGraph V) (S : Finset V) (w a b c : V)
    (hw : w ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hwa : H.Adj w a) (hwb : H.Adj w b)
    (hwc : H.Adj w c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Tri H S ∨ Tri Hᶜ S := by
  by_cases h1 : H.Adj a b
  · exact Or.inl ⟨w, hw, a, ha, b, hb, hwa, hwb, h1⟩
  by_cases h2 : H.Adj a c
  · exact Or.inl ⟨w, hw, a, ha, c, hc, hwa, hwc, h2⟩
  by_cases h3 : H.Adj b c
  · exact Or.inl ⟨w, hw, b, hb, c, hc, hwb, hwc, h3⟩
  exact Or.inr ⟨a, ha, b, hb, c, hc, (H.compl_adj a b).mpr ⟨hab, h1⟩,
    (H.compl_adj a c).mpr ⟨hac, h2⟩, (H.compl_adj b c).mpr ⟨hbc, h3⟩⟩

/-- R(3,3) ≤ 6 inside any set of six vertices. -/
private lemma tri_of_six {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : 6 ≤ S.card) : Tri G S ∨ Tri Gᶜ S := by
  obtain ⟨w, hw⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S.erase w) (fun x => G.Adj w x)
  rw [Finset.card_erase_of_mem hw] at hsplit
  rcases (by omega : 2 < ((S.erase w).filter (fun x => G.Adj w x)).card ∨
      2 < ((S.erase w).filter (fun x => ¬ G.Adj w x)).card) with h | h
  · obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
    simp only [Finset.mem_filter, Finset.mem_erase] at ha hb hc
    exact tri_of_three G S w a b c hw ha.1.2 hb.1.2 hc.1.2 ha.2 hb.2 hc.2 hab hac hbc
  · obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
    simp only [Finset.mem_filter, Finset.mem_erase] at ha hb hc
    have := tri_of_three Gᶜ S w a b c hw ha.1.2 hb.1.2 hc.1.2
      ((G.compl_adj w a).mpr ⟨Ne.symm ha.1.1, ha.2⟩) ((G.compl_adj w b).mpr ⟨Ne.symm hb.1.1, hb.2⟩)
      ((G.compl_adj w c).mpr ⟨Ne.symm hc.1.1, hc.2⟩) hab hac hbc
    rw [compl_compl] at this
    exact this.symm

private lemma not_cliqueFree_of_tri {V : Type} [DecidableEq V] (H : SimpleGraph V) (S : Finset V)
    (h : Tri H S) : ¬ H.CliqueFree 3 := by
  obtain ⟨a, _, b, _, c, _, hab, hac, hbc⟩ := h
  exact fun hf => hf {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

theorem solution (n : ℕ) (hn : 10 ≤ n) (G : SimpleGraph (Fin n)) :
    ¬ G.CliqueFree 3 ∨ ¬ Gᶜ.CliqueFree 4 := by
  classical
  let v : Fin n := ⟨0, by omega⟩
  have hlt := G.degree_lt_card_verts v
  have hdeg : Gᶜ.degree v = Fintype.card (Fin n) - 1 - G.degree v := G.degree_compl v
  rw [Fintype.card_fin] at hlt hdeg
  rcases (by omega : 4 ≤ G.degree v ∨ 6 ≤ Gᶜ.degree v) with h | h
  · -- four G-neighbours of v: either two are adjacent, or they span a 4-clique of Gᶜ
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
    by_cases hex : ∃ a ∈ G.neighborFinset v, ∃ b ∈ G.neighborFinset v, G.Adj a b
    · obtain ⟨a, ha, b, hb, hab⟩ := hex
      rw [SimpleGraph.mem_neighborFinset] at ha hb
      exact Or.inl fun hf => hf {v, a, b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hb, hab⟩)
    · push Not at hex
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq h
      refine Or.inr fun hf => hf T ⟨?_, hTc⟩
      intro a ha b hb hab
      exact (G.compl_adj a b).mpr ⟨hab, hex a (hT (Finset.mem_coe.mp ha)) b (hT (Finset.mem_coe.mp hb))⟩
  · -- six Gᶜ-neighbours of v: R(3,3) among them
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
    rcases tri_of_six G (Gᶜ.neighborFinset v) h with ht | ht
    · exact Or.inl (not_cliqueFree_of_tri G _ ht)
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := ht
      rw [SimpleGraph.mem_neighborFinset] at ha hb hc
      refine Or.inr fun hf => hf (insert v {a, b, c}) ?_
      refine (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩).insert ?_
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption

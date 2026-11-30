-- Prove2me | solution 1 for PivotADO.OneHop.two_mul_edges_ge_card
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:16:07.639358+00:00
-- url     : https://prove2.me/submissions/b104a245-c36f-440b-b10d-3b59d9b94e13

import Definitions.hex_df.hex_a8.Def_PivotADO_OneHop_Oracle

set_option autoImplicit false
open scoped Classical
open scoped ENNReal

namespace PivotADO.OneHop.SolTWO
open PivotADO.OneHop

theorem weight_lt_top {V : Type*} (H : WeightedGraph V) (a b : V) (h : H.weight a b < ⊤) :
    a = b ∨ H.graph.Adj a b := by
  unfold WeightedGraph.weight at h
  by_cases hab : a = b
  · exact Or.inl hab
  · rw [if_neg hab] at h
    by_cases hadj : H.graph.Adj a b
    · exact Or.inr hadj
    · rw [if_neg hadj] at h; exact absurd h (lt_irrefl _)

theorem exists_H_adj {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) (k : ℝ)
    (O : Oracle G r k) (v w : V) (hvw : G.Adj v w) : ∃ x, O.storage.graph.Adj v x := by
  have hb := (O.bounds v w).2
  have hd : distance G v w = 1 := by
    unfold distance; rw [SimpleGraph.edist_eq_one_iff_adj.mpr hvw]; simp
  rw [hd, mul_one] at hb
  have hlt : estimate O.storage O.pivots v w < ⊤ := lt_of_le_of_lt hb ENNReal.ofReal_lt_top
  unfold estimate at hlt
  obtain ⟨pu, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hpu, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨pv, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hpv, hlt⟩ := iInf_lt_iff.mp hlt
  unfold walkWeight at hlt
  have h1 : O.storage.weight v pu < ⊤ := lt_of_le_of_lt (le_trans le_self_add le_self_add) hlt
  have h2 : O.storage.weight pu pv < ⊤ :=
    lt_of_le_of_lt (le_trans le_add_self le_self_add) hlt
  have h3 : O.storage.weight pv w < ⊤ := lt_of_le_of_lt le_add_self hlt
  by_contra hno
  push Not at hno
  rcases weight_lt_top _ _ _ h1 with rfl | h1
  · rcases weight_lt_top _ _ _ h2 with rfl | h2
    · rcases weight_lt_top _ _ _ h3 with rfl | h3
      · exact G.loopless.irrefl _ hvw
      · exact hno _ h3
    · exact hno _ h2
  · exact hno _ h1

end PivotADO.OneHop.SolTWO

open PivotADO.OneHop

theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d r : ℕ) (k : ℝ) (hd : G.IsRegularOfDegree d) (hdpos : 1 ≤ d)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (O : Oracle G r k) :
    Fintype.card V ≤ 2 * edgeCount O.storage.graph := by
  classical
  have hdeg : ∀ v, 1 ≤ O.storage.graph.degree v := by
    intro v
    have : 0 < G.degree v := by rw [hd v]; omega
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp this
    obtain ⟨x, hx⟩ := PivotADO.OneHop.SolTWO.exists_H_adj G r k O v w hw
    exact (O.storage.graph.degree_pos_iff_exists_adj v).mpr ⟨x, hx⟩
  have hsum := O.storage.graph.sum_degrees_eq_twice_card_edges
  have hcard : edgeCount O.storage.graph = (O.storage.graph.edgeFinset).card := by
    unfold edgeCount
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [hcard, ← hsum]
  calc Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun v _ => hdeg v)

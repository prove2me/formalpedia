-- Prove2me | solution 1 for SquareMaximality.treeCount_lt_of_connected_of_added_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:31:28.600622+00:00
-- url     : https://prove2.me/submissions/7fd11530-162a-428d-acde-53f5236aa054

import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
universe u
variable {V : Type u} [Finite V]
variable {G H : SimpleGraph V}
namespace SquareMaximality
theorem _root_.solution
    (hG : G.Connected) (hGH : G ≤ H) {u v : V}
    (huvH : H.Adj u v) (huvG : ¬G.Adj u v) :
    treeCount G < treeCount H := by
  unfold treeCount
  apply Set.Finite.card_lt_card (Set.toFinite _)
  constructor
  · rintro T ⟨hTG, hT⟩
    exact ⟨hTG.trans hGH, hT⟩
  · intro hreverse
    have huv_ne : u ≠ v := huvH.ne
    have hedge_le : edge u v ≤ H := (edge_le_iff H).2 (Or.inr huvH)
    have hedge_acyclic : (edge u v).IsAcyclic := by
      have hnot_reachable : ¬(⊥ : SimpleGraph V).Reachable u v := by
        exact fun hreach ↦ huv_ne (reachable_bot.mp hreach)
      rw [← bot_sup_eq (edge u v)]
      exact isAcyclic_bot.sup_edge_of_not_reachable hnot_reachable
    have hH : H.Connected := hG.mono hGH
    obtain ⟨T, hedgeT, hTH, hT⟩ :=
      hH.exists_isTree_le_of_le_of_isAcyclic hedge_le hedge_acyclic
    have hT_in_H : T ∈ {T : SimpleGraph V | T ≤ H ∧ T.IsTree} := ⟨hTH, hT⟩
    have hT_in_G : T ∈ {T : SimpleGraph V | T ≤ G ∧ T.IsTree} := hreverse hT_in_H
    apply huvG
    apply hT_in_G.1
    apply hedgeT
    exact (edge_adj u v u v).2 ⟨Or.inl ⟨rfl, rfl⟩, huv_ne⟩
end SquareMaximality

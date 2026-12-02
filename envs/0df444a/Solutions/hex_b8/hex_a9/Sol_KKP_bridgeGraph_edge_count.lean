-- Prove2me | solution 1 for KKP.bridgeGraph_edge_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:01:09.830688+00:00
-- url     : https://prove2.me/submissions/fb56748c-9f6a-424c-a01c-d2112672d97d

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Theorems.hex_14.hex_d1.Thm_KKP_zero_coordinate_card
public import Theorems.hex_65.hex_18.Thm_KKP_zero_pair_card
public import Theorems.hex_4f.hex_a1.Thm_KKP_sum_zero_coordinate_nat

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) :
    (bridgeGraph s).edgeFinset.card = 3 * s ^ 2 + 7 := by
  have hdegree (v : BridgeVertex s) : (bridgeGraph s).degree v =
      ∑ w : BridgeVertex s, if (bridgeGraph s).Adj v w then 1 else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    simp
  have hsum : (∑ v : BridgeVertex s, ∑ w : BridgeVertex s,
      if (bridgeGraph s).Adj v w then (1 : ℕ) else 0) = 6 * s ^ 2 + 14 := by
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib,
      bridgeGraph, bridgeAdj, Fin.sum_univ_succ, sum_zero_coordinate_nat s hs]
    rw [zero_coordinate_card s hs, zero_pair_card s hs]
    ring
  have h := (bridgeGraph s).sum_degrees_eq_twice_card_edges
  simp_rw [hdegree] at h
  rw [hsum] at h
  omega
end KKP

-- Prove2me | solution 1 for KKP.adjacency_witnessU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:00:12.130419+00:00
-- url     : https://prove2.me/submissions/1ce4edc2-2282-481b-8647-77f4e26a2885

module
public import Definitions.hex_54.hex_99.Def_KKP_Bridge
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Theorems.hex_65.hex_18.Thm_KKP_zero_pair_card
public import Theorems.hex_2d.hex_19.Thm_KKP_sum_zero_coordinate


set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 0 < s) (v : BridgeVertex s) :
    ((bridgeGraph s).adjMatrix ℝ *ᵥ witnessU s) v =
      match v with
      | .inl _ => 2 * (s : ℝ)
      | .inr b => if b.val = 0 then 1 else 0 := by
  cases v with
  | inl p =>
    rcases p with ⟨i, a⟩
    fin_cases i <;>
      simp [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        SimpleGraph.adjMatrix, bridgeGraph, bridgeAdj, witnessU, Fin.sum_univ_succ]
    all_goals ring
  | inr b =>
    by_cases hb : b.val = 0 <;>
      simp [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        SimpleGraph.adjMatrix, bridgeGraph, bridgeAdj, witnessU,
        Fin.sum_univ_succ, hb, sum_zero_coordinate s hs, zero_pair_card s hs]
end KKP

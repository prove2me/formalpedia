-- Prove2me | solution 1 for SquareMaximality.spanningSubgraph_squareMaximality_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:36:53.784371+00:00
-- url     : https://prove2.me/submissions/90757326-d604-4e19-be20-5080c6ac31ac

import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Theorems.hex_82.hex_f0.Thm_SquareMaximality_treeCount_mono
import Theorems.hex_6f.hex_b0.Thm_SquareMaximality_squareMaximality_of_inputs


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
namespace SquareMaximality
theorem _root_.solution
    {κ : ℝ} (inputs : MaximalityInputs κ)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2)
    (G : SimpleGraph {p : Point // p ∈ S}) (hG : G ≤ inducedGrid S) :
    treeCount G ≤ tauRect n n := by
  calc
    treeCount G ≤ treeCount (inducedGrid S) := treeCount_mono hG
    _ = tau S := rfl
    _ ≤ tauRect n n := squareMaximality_of_inputs inputs hn S hcard
end SquareMaximality

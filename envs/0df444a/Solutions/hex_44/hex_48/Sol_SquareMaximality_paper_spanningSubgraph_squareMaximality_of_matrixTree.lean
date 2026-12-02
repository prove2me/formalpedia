-- Prove2me | solution 1 for SquareMaximality.paper_spanningSubgraph_squareMaximality_of_matrixTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:26:10.46061+00:00
-- url     : https://prove2.me/submissions/3de0377d-978e-4216-9a77-76dd9a771c33

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Theorems.hex_f8.hex_c3.Thm_SquareMaximality_StagedEqualityInputs_toEqualityInputs
import Theorems.hex_bb.hex_86.Thm_SquareMaximality_spanningSubgraph_squareMaximality_of_inputs


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2)
    (G : SimpleGraph {p : Point // p ∈ S}) (hG : G ≤ inducedGrid S) :
    treeCount G ≤ tauRect n n :=
  spanningSubgraph_squareMaximality_of_inputs
    (EqualityInputs.toMaximalityInputs
      (StagedEqualityInputs.toEqualityInputs
        (stagedEqualityInputs_of_matrixTree hMatrixTree)))
    hn S hcard G hG
end SquareMaximality

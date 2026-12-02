-- Prove2me | solution 1 for SquareMaximality.paper_squareMaximality_of_matrixTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:26:13.540286+00:00
-- url     : https://prove2.me/submissions/90bf19a0-91aa-4128-a1bb-f132f52c3ea3

import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
import Definitions.hex_4e.hex_1d.Def_SquareMaximality_Paper
import Theorems.hex_32.hex_96.Thm_SquareMaximality_PaperStagedInputs_squareMaximality
import Theorems.hex_95.hex_c9.Thm_SquareMaximality_StagedEqualityInputs_squareMaximality


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S ≤ tauRect n n :=
  StagedEqualityInputs.squareMaximality
    (stagedEqualityInputs_of_matrixTree hMatrixTree) hn S hcard
end SquareMaximality

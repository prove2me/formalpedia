-- Prove2me | solution 1 for SquareMaximality.Dual.squarePrefixMultiplierUpperBound_four_of_matrixTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:18:21.199344+00:00
-- url     : https://prove2.me/submissions/57499677-b62f-4e83-bc23-eb7d0d3d08da

import Definitions.hex_40.hex_3c.Def_SquareMaximality_Dual_TappWindowScan
import Definitions.hex_5b.hex_f0.Def_SquareMaximality_Dual_TappPrefixBounds
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_b8.hex_b7.Def_SquareMaximality_Dual_TappRayleigh
import Theorems.hex_42.hex_89.Thm_SquareMaximality_Dual_squareCompleteStepResistanceUpperBound_of_matrixTree
import Theorems.hex_45.hex_b0.Thm_SquareMaximality_Dual_squarePrefixMultiplierUpperBound_four_of_complete


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0}) :
    SquarePrefixMultiplierUpperBound 4 :=
  squarePrefixMultiplierUpperBound_four_of_complete
    (squareCompleteStepResistanceUpperBound_of_matrixTree hMatrixTree)
end SquareMaximality.Dual

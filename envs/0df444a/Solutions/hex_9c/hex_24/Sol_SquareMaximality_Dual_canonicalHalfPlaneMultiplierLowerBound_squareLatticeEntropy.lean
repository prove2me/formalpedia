-- Prove2me | solution 1 for SquareMaximality.Dual.canonicalHalfPlaneMultiplierLowerBound_squareLatticeEntropy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:20:26.23422+00:00
-- url     : https://prove2.me/submissions/13fc2122-1d17-47ec-b4a7-8b01034a775d

import Definitions.hex_40.hex_3c.Def_SquareMaximality_Dual_TappWindowScan
import Definitions.hex_5b.hex_f0.Def_SquareMaximality_Dual_TappPrefixBounds
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_b8.hex_b7.Def_SquareMaximality_Dual_TappRayleigh
import Theorems.hex_b5.hex_0c.Thm_SquareMaximality_Dual_squarePrefixMultiplierUpperBound_four_of_matrixTree
import Theorems.hex_0a.hex_6a.Thm_SquareMaximality_Dual_squareScanMultiplierUpperBound_of_window
import Theorems.hex_e6.hex_27.Thm_SquareMaximality_Dual_exp_squareLatticeEntropy_le_of_scan_bounds
import Theorems.hex_e0.hex_ab.Thm_SquareMaximality_rectangleCofactorInput_of_labeledMatrixTree


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0}) :
    CanonicalHalfPlaneMultiplierLowerBound squareLatticeEntropy := by
  intro z X Y hx hy
  exact exp_squareLatticeEntropy_le_of_scan_bounds
    (rectangleCofactorInput_of_labeledMatrixTree hMatrixTree)
    z hx hy (squarePrefixMultiplierUpperBound_four_of_matrixTree hMatrixTree)
    (squareScanMultiplierUpperBound_of_window hMatrixTree z X Y hx hy)
end SquareMaximality.Dual

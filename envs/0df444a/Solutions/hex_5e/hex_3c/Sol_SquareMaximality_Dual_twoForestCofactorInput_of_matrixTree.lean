-- Prove2me | solution 1 for SquareMaximality.Dual.twoForestCofactorInput_of_matrixTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:28:07.804343+00:00
-- url     : https://prove2.me/submissions/1d06ade5-8920-435a-b9cf-980d0396fe72

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
import Theorems.hex_5e.hex_a6.Thm_SquareMaximality_Dual_spanningForestCount_eq_reducedLaplacian_det_of_matrixTree
import Theorems.hex_f2.hex_b1.Thm_SquareMaximality_Dual_abTwoForestCount_eq_adjugate_of_matrixTree

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace SquareMaximality.Dual
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0}) :
    TwoForestCofactorInput := by
  intro V _ _ G _ a b hab hnotadj hG
  exact ⟨spanningForestCount_eq_reducedLaplacian_det_of_matrixTree
      hMatrixTree G hG b,
    abTwoForestCount_eq_adjugate_of_matrixTree
      hMatrixTree G hG a b hab hnotadj⟩
end SquareMaximality.Dual

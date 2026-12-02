-- Prove2me | solution 1 for SquareMaximality.Dual.treeCount_squareGrid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:26:58.500408+00:00
-- url     : https://prove2.me/submissions/b6b8c9b2-19c8-4471-9ca1-c42654106b0f

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Theorems.hex_ef.hex_8f.Thm_SquareMaximality_Dual_rectanglePrimal_toSimpleGraph


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
namespace SquareMaximality.Dual
theorem _root_.solution (n : ℕ) :
    treeCount (squareGrid n) = tauRect n n := by
  rw [squareGrid, rectanglePrimal_toSimpleGraph]
  unfold tauRect tau
  exact (treeCount_congr (standardRectangleGridIso n n)).symm
end SquareMaximality.Dual

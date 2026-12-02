-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.hasSum_evenClosedWordTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:26:57.853138+00:00
-- url     : https://prove2.me/submissions/21ad11e2-fdee-4d51-b44a-61c983735d2d

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_8a.hex_73.Thm_SquareMaximality_ClosedWalk_summable_evenClosedWordTerm
import Theorems.hex_29.hex_1d.Thm_SquareMaximality_ClosedWalk_tsum_evenClosedWordTerm

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    HasSum Boundary.evenClosedWordTerm
      (Real.log 4 - squareLatticeEntropy) := by
  rw [← tsum_evenClosedWordTerm]
  exact summable_evenClosedWordTerm.hasSum
end SquareMaximality.ClosedWalk

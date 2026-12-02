-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.centralLogGenerating_eq_tsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:13:20.17714+00:00
-- url     : https://prove2.me/submissions/56c6b30b-70a5-4a5c-84be-fecf0e970df6

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (t : ℝ) :
    centralLogGenerating t =
      ∑' n : ℕ, centralLogTerm n * t ^ (n + 1) := by
  rw [centralLogGenerating]
  apply tsum_congr
  intro n
  rfl
end SquareMaximality.ClosedWalk

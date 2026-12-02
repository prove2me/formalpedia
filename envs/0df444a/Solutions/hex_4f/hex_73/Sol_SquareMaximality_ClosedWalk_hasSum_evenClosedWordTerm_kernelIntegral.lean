-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.hasSum_evenClosedWordTerm_kernelIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:28:32.490045+00:00
-- url     : https://prove2.me/submissions/221b827b-d3d6-473b-aa6e-f51a8e4aa44a

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_66.hex_bc.Thm_SquareMaximality_ClosedWalk_hasSum_evenClosedWordTerm
import Theorems.hex_c5.hex_02.Thm_SquareMaximality_Rectangle_Entropy_kernelIntegral_eq_squareLatticeEntropy


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    HasSum Boundary.evenClosedWordTerm
      (Real.log 4 - Rectangle.Trapezoid.kernelIntegral) := by
  rw [Rectangle.Entropy.kernelIntegral_eq_squareLatticeEntropy]
  exact hasSum_evenClosedWordTerm
end SquareMaximality.ClosedWalk

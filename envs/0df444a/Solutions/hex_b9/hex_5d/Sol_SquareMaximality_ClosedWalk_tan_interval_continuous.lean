-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.tan_interval_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:16:58.982877+00:00
-- url     : https://prove2.me/submissions/ea713466-75e3-45e7-b228-6196840e154a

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
theorem _root_.solution :
    ContinuousOn Real.tan ([[ (0 : ℝ), Real.pi / 4 ]]) := by
  apply Real.continuousOn_tan_Ioo.mono
  intro θ hθ
  rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at hθ
  exact ⟨by nlinarith [hθ.1, Real.pi_pos],
    by nlinarith [hθ.2, Real.pi_pos]⟩
end SquareMaximality.ClosedWalk

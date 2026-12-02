-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.integral_log_cos_quarter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:25:00.284132+00:00
-- url     : https://prove2.me/submissions/7af1cdc9-fc65-4854-b04e-9f54571e5cd1

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_a4.hex_5d.Thm_SquareMaximality_ClosedWalk_integral_log_sin_quarter_add_log_cos_quarter
import Theorems.hex_c7.hex_8c.Thm_SquareMaximality_ClosedWalk_integral_log_cos_sub_log_sin_quarter_eq_catalanConstant

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    (∫ θ in (0 : ℝ)..Real.pi / 4, Real.log (Real.cos θ)) =
      catalanConstant / 2 - Real.pi * Real.log 2 / 4 := by
  have hsum := integral_log_sin_quarter_add_log_cos_quarter
  have hdiff := integral_log_cos_sub_log_sin_quarter_eq_catalanConstant
  nlinarith
end SquareMaximality.ClosedWalk

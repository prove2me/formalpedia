-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.neg_integral_log_tan_quarter_eq_catalanConstant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:21:25.142377+00:00
-- url     : https://prove2.me/submissions/ae61baeb-4cf6-4b72-b222-7ce1b59205e8

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_fd.hex_d9.Thm_SquareMaximality_ClosedWalk_integral_neg_log_div_one_add_sq_eq_catalanConstant
import Theorems.hex_dc.hex_3b.Thm_SquareMaximality_ClosedWalk_integral_log_tan_quarter_eq_log_div_one_add_sq

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    -(∫ θ in (0 : ℝ)..Real.pi / 4, Real.log (Real.tan θ)) =
      catalanConstant := by
  rw [integral_log_tan_quarter_eq_log_div_one_add_sq,
    integral_neg_log_div_one_add_sq_eq_catalanConstant]
end SquareMaximality.ClosedWalk

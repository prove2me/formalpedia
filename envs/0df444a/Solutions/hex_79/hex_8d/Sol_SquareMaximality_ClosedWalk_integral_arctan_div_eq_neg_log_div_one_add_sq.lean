-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.integral_arctan_div_eq_neg_log_div_one_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:18:51.863497+00:00
-- url     : https://prove2.me/submissions/2f046e60-55da-4da4-a496-72611e816e98

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_0c.hex_0f.Thm_SquareMaximality_ClosedWalk_hasDerivAt_arctanLogProduct
import Theorems.hex_7a.hex_37.Thm_SquareMaximality_ClosedWalk_intervalIntegrable_arctan_div
import Theorems.hex_ad.hex_d5.Thm_SquareMaximality_ClosedWalk_intervalIntegrable_log_div_one_add_sq
import Theorems.hex_29.hex_5c.Thm_SquareMaximality_ClosedWalk_intervalIntegrable_arctanLogDerivative
import Theorems.hex_84.hex_c7.Thm_SquareMaximality_ClosedWalk_tendsto_arctanLogProduct_zero_right
import Theorems.hex_21.hex_09.Thm_SquareMaximality_ClosedWalk_tendsto_arctanLogProduct_one_left

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    (∫ u in (0 : ℝ)..1, Real.arctan u / u) =
      -(∫ u in (0 : ℝ)..1, Real.log u / (1 + u ^ 2)) := by
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f := arctanLogProduct) (f' := arctanLogDerivative)
    (fa := (0 : ℝ)) (fb := (0 : ℝ)) (by norm_num : (0 : ℝ) < 1)
    (fun u hu => hasDerivAt_arctanLogProduct hu.1)
    intervalIntegrable_arctanLogDerivative
    tendsto_arctanLogProduct_zero_right tendsto_arctanLogProduct_one_left
  unfold arctanLogDerivative at hfund
  rw [intervalIntegral.integral_add intervalIntegrable_arctan_div
    intervalIntegrable_log_div_one_add_sq] at hfund
  linarith
end SquareMaximality.ClosedWalk

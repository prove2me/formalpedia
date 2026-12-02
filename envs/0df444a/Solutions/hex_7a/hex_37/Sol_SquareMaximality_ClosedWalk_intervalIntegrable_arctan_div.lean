-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.intervalIntegrable_arctan_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:14:18.721048+00:00
-- url     : https://prove2.me/submissions/de0a85d8-9c5b-4f8b-b4bb-b7df7164347e

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_87.hex_11.Thm_SquareMaximality_Rectangle_Entropy_integral_rationalKernel_eq_arctan_div
import Theorems.hex_65.hex_f2.Thm_SquareMaximality_Rectangle_Entropy_rationalKernel_continuous


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    IntervalIntegrable (fun u : ℝ => Real.arctan u / u) volume 0 1 := by
  have hcontinuous : Continuous (fun u : ℝ =>
      ∫ v in (0 : ℝ)..1, Rectangle.Entropy.rationalKernel u v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      Rectangle.Entropy.rationalKernel_continuous 0 1
  have hint : IntervalIntegrable (fun u : ℝ =>
      ∫ v in (0 : ℝ)..1, Rectangle.Entropy.rationalKernel u v) volume 0 1 :=
    hcontinuous.intervalIntegrable 0 1
  apply hint.congr_uIoo
  intro u hu
  norm_num at hu
  exact Rectangle.Entropy.integral_rationalKernel_eq_arctan_div hu.1.ne'
end SquareMaximality.ClosedWalk

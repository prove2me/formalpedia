-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.integral_sin_pow_even_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:17:20.361715+00:00
-- url     : https://prove2.me/submissions/6e749f5b-04d7-463f-9cf0-13ddd7a8c270

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_f2.hex_54.Thm_SquareMaximality_ClosedWalk_integral_sin_pow_even_full

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (n : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (2 * n)) =
      (Real.pi / 2) * normalizedCentralBinom n := by
  have hleft : IntervalIntegrable (fun θ : ℝ => Real.sin θ ^ (2 * n)) volume
      (0 : ℝ) (Real.pi / 2) :=
    (Real.continuous_sin.pow _).intervalIntegrable _ _
  have hright : IntervalIntegrable (fun θ : ℝ => Real.sin θ ^ (2 * n)) volume
      (Real.pi / 2) Real.pi :=
    (Real.continuous_sin.pow _).intervalIntegrable _ _
  have hsplit :
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * n)) =
        2 * (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (2 * n)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright]
    conv =>
      left
      right
      arg 1
      intro θ
      rw [← Real.sin_pi_sub]
    rw [intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => Real.sin θ ^ (2 * n)), sub_self,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    ring
  rw [integral_sin_pow_even_full] at hsplit
  linarith
end SquareMaximality.ClosedWalk

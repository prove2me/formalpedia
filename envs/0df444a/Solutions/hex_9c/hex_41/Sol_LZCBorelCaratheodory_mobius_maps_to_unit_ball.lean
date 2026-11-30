-- Prove2me | solution 1 for LZCBorelCaratheodory.mobius_maps_to_unit_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:17:10.211374+00:00
-- url     : https://prove2.me/submissions/60eea237-9e2e-4c97-a4cc-ca4f630d3230

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory

set_option autoImplicit false
open Complex Real Filter Topology
open scoped BigOperators ComplexConjugate
open LZCBorelCaratheodory
noncomputable section
namespace LZCBorelCaratheodory
theorem _root_.solution (a : ℝ) (ha : 0 < a) (w : ℂ)
    (hw : w.re < a) : ‖mobius a w‖ < 1 := by
  unfold mobius
  -- Need to show |w/(2a - w)| < 1, i.e., |w| < |2a - w|
  rw [norm_div]
  rw [div_lt_one]
  · -- Show |w| < |2a - w|
    have norm_sq_ineq : Complex.normSq w < Complex.normSq ((2 * a : ℂ) - w) := by
      rw [Complex.normSq_apply, Complex.normSq_apply]
      simp [sub_re, sub_im, ofReal_re, ofReal_im]
      -- w.re² + w.im² < (2a - w.re)² + w.im²
      nlinarith [sq_nonneg (a - w.re), hw]
    calc ‖w‖
        = Real.sqrt (Complex.normSq w) := by rw [Complex.norm_def]
      _ < Real.sqrt (Complex.normSq ((2 * a : ℂ) - w)) :=
          Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) norm_sq_ineq
      _ = ‖(2 * a : ℂ) - w‖ := by rw [Complex.norm_def]
  · -- Show 2a - w ≠ 0
    exact norm_pos_iff.mpr <| by
      intro h_eq
      have h_re_eq : (2 * a : ℂ).re = w.re := by
        have := congr_arg Complex.re h_eq
        simp [sub_re] at this
        linarith
      have : 2 * a = w.re := by simpa using h_re_eq
      linarith
end LZCBorelCaratheodory

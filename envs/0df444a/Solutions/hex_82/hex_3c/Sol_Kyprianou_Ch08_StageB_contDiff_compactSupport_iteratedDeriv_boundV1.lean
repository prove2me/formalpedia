-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.contDiff_compactSupport_iteratedDeriv_boundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:33:48.121564+00:00
-- url     : https://prove2.me/submissions/a188e672-5748-4904-9c5f-f8df8fcbf099

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (n : ℕ)
    (hf : ContDiff ℝ n f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ n, ∀ x, ‖iteratedDeriv j f x‖ ≤ C := by
  have hs' (j : ℕ) : HasCompactSupport (iteratedDeriv j f) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hs
    | succ j ih =>
      simpa only [iteratedDeriv_succ] using ih.deriv
  have hfc := (contDiff_nat_iff_iteratedDeriv.mp hf).1
  have hEach (j : ℕ) (hj : j ≤ n) : ∃ B : ℝ, ∀ x, ‖iteratedDeriv j f x‖ ≤ B := by
    exact (hfc j hj).bounded_above_of_compact_support (hs' j)
  classical
  let B : ℕ → ℝ := fun j => if hj : j ≤ n then (hEach j hj).choose else 0
  let C : ℝ := ∑ j ∈ Finset.range (n+1), |B j|
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨C, hC0, ?_⟩
  intro j hj x
  have hb : ‖iteratedDeriv j f x‖ ≤ B j := by
    simpa only [B, dif_pos hj] using (hEach j hj).choose_spec x
  exact hb.trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (B i)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))


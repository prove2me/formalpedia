-- Prove2me | solution 1 for Chemotaxis.Paper1.bounded_solution_unique_of_iteratedDeriv_two_eq
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:46:00.884299+00:00
-- url     : https://prove2.me/submissions/9f957ccc-5a4c-411c-bfd7-b0b9af61911d

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

theorem solution
    {W : ℝ → ℝ}
    (hW_diff : Differentiable ℝ W)
    (hW'_diff : Differentiable ℝ (deriv W))
    (hW_eq : ∀ x, deriv (deriv W) x = W x)
    (hW_bdd : ∃ M : ℝ, ∀ x, |W x| ≤ M)
    (hW'_bdd : ∃ M : ℝ, ∀ x, |deriv W x| ≤ M) :
    ∀ x, W x = 0 := by
  -- Step 1: define u(x) = (W(x) + W'(x))·e^{-x}
  set u : ℝ → ℝ := fun x => (W x + deriv W x) * Real.exp (-x) with hu_def
  -- Step 2: deriv u x = 0 (from W'' = W and chain rule)
  have hexp_neg_at : ∀ x, HasDerivAt (fun y => Real.exp (-y))
      (-Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun y => -y) (-1 : ℝ) x := by
      have hsimpa := (hasDerivAt_id x).neg
      exact hsimpa
    convert h1.exp using 1; ring
  have hexp_neg_diff : Differentiable ℝ (fun y => Real.exp (-y)) :=
    fun x => (hexp_neg_at x).differentiableAt
  have hu_diff : Differentiable ℝ u :=
    fun x => ((hW_diff x).add (hW'_diff x)).mul (hexp_neg_diff x)
  have hu_deriv : ∀ x, deriv u x = 0 := by
    intro x
    have hWplus_at : HasDerivAt (fun y => W y + deriv W y)
        (deriv W x + deriv (deriv W) x) x :=
      (hW_diff x).hasDerivAt.add (hW'_diff x).hasDerivAt
    have hu_at : HasDerivAt u
        ((deriv W x + deriv (deriv W) x) * Real.exp (-x) +
         (W x + deriv W x) * (-Real.exp (-x))) x :=
      hWplus_at.mul (hexp_neg_at x)
    rw [hu_at.deriv, hW_eq x]
    ring
  -- Step 3: u is constant
  have hu_const : ∀ x, u x = u 0 :=
    fun x => is_const_of_deriv_eq_zero hu_diff hu_deriv x 0
  -- Step 4: u(x) = u(0) implies W(x) + W'(x) = u(0)·e^x
  have hWW' : ∀ x, W x + deriv W x = u 0 * Real.exp x := by
    intro x
    have h_eq : (W x + deriv W x) * Real.exp (-x) = u 0 := hu_const x
    have hexp_inv_mul : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc W x + deriv W x
        = (W x + deriv W x) * 1 := by ring
      _ = (W x + deriv W x) * (Real.exp (-x) * Real.exp x) := by
          rw [hexp_inv_mul]
      _ = ((W x + deriv W x) * Real.exp (-x)) * Real.exp x := by ring
      _ = u 0 * Real.exp x := by rw [h_eq]
  -- Step 5: boundedness of W + W' at +∞ forces u(0) = 0
  have hu0_zero : u 0 = 0 := by
    by_contra hu0_ne
    -- u 0 ≠ 0. Then |W + W'| = |u 0| · exp x grows unboundedly.
    obtain ⟨MW, hMW⟩ := hW_bdd
    obtain ⟨MW', hMW'⟩ := hW'_bdd
    -- |W + W'| ≤ MW + MW' globally
    have hWW'_bdd : ∀ x, |W x + deriv W x| ≤ MW + MW' := fun x => by
      have h1 : |W x + deriv W x| ≤ |W x| + |deriv W x| := abs_add_le _ _
      linarith [hMW x, hMW' x]
    -- Pick x large enough that |u 0| · exp x > MW + MW'
    have hu0_pos : 0 < |u 0| := abs_pos.mpr hu0_ne
    -- exp grows to ∞, so eventually exp x > (MW+MW')/|u 0|
    have hMW_nn : 0 ≤ MW + MW' := by
      have := hMW 0; have := hMW' 0
      linarith [abs_nonneg (W 0), abs_nonneg (deriv W 0)]
    have hgoal : ∃ x : ℝ, (MW + MW') / |u 0| < Real.exp x := by
      have := Real.tendsto_exp_atTop
      obtain ⟨x, hx⟩ := (this.eventually_gt_atTop ((MW + MW') / |u 0|)).exists
      exact ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hgoal
    have h1 : MW + MW' < |u 0| * Real.exp x := by
      rw [div_lt_iff₀ hu0_pos] at hx
      linarith
    -- But W + W' = u 0 · exp x, so |W + W'| = |u 0| · exp x
    have h2 : |W x + deriv W x| = |u 0| * Real.exp x := by
      rw [hWW' x, abs_mul, abs_of_pos (Real.exp_pos _)]
    -- Combining: MW + MW' < |W x + deriv W x| ≤ MW + MW'. Contradiction.
    linarith [hWW'_bdd x, h2, h1]
  -- Step 6: W + W' ≡ 0
  have hWW'_zero : ∀ x, W x + deriv W x = 0 := fun x => by
    rw [hWW' x, hu0_zero]; simp
  -- Step 7: symmetric argument with v(x) = (W - W')·e^x gives W - W' ≡ 0
  set v : ℝ → ℝ := fun x => (W x - deriv W x) * Real.exp x with hv_def
  have hexp_at : ∀ x, HasDerivAt (fun y => Real.exp y) (Real.exp x) x :=
    fun x => Real.hasDerivAt_exp x
  have hv_diff : Differentiable ℝ v :=
    fun x => ((hW_diff x).sub (hW'_diff x)).mul (hexp_at x).differentiableAt
  have hv_deriv : ∀ x, deriv v x = 0 := by
    intro x
    have hWminus_at : HasDerivAt (fun y => W y - deriv W y)
        (deriv W x - deriv (deriv W) x) x :=
      (hW_diff x).hasDerivAt.sub (hW'_diff x).hasDerivAt
    have hv_at : HasDerivAt v
        ((deriv W x - deriv (deriv W) x) * Real.exp x +
         (W x - deriv W x) * Real.exp x) x :=
      hWminus_at.mul (hexp_at x)
    rw [hv_at.deriv, hW_eq x]
    ring
  have hv_const : ∀ x, v x = v 0 :=
    fun x => is_const_of_deriv_eq_zero hv_diff hv_deriv x 0
  have hWmW'_eq : ∀ x, W x - deriv W x = v 0 * Real.exp (-x) := by
    intro x
    have h_eq : (W x - deriv W x) * Real.exp x = v 0 := hv_const x
    have hexp_inv_mul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc W x - deriv W x
        = (W x - deriv W x) * 1 := by ring
      _ = (W x - deriv W x) * (Real.exp x * Real.exp (-x)) := by
          rw [hexp_inv_mul]
      _ = ((W x - deriv W x) * Real.exp x) * Real.exp (-x) := by ring
      _ = v 0 * Real.exp (-x) := by rw [h_eq]
  have hv0_zero : v 0 = 0 := by
    by_contra hv0_ne
    obtain ⟨MW, hMW⟩ := hW_bdd
    obtain ⟨MW', hMW'⟩ := hW'_bdd
    have hWmW'_bdd : ∀ x, |W x - deriv W x| ≤ MW + MW' := fun x => by
      have h1 : |W x - deriv W x| ≤ |W x| + |deriv W x| := abs_sub _ _
      linarith [hMW x, hMW' x]
    have hv0_pos : 0 < |v 0| := abs_pos.mpr hv0_ne
    -- Find x with exp(-x) > (MW+MW')/|v 0|.
    -- exp(-x) → +∞ as x → -∞, so take x very negative.
    have hcompose : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop := by
      have h1 : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
      exact Real.tendsto_exp_atTop.comp h1
    obtain ⟨x, hx⟩ :=
      (hcompose.eventually_gt_atTop ((MW + MW') / |v 0|)).exists
    have h1 : MW + MW' < |v 0| * Real.exp (-x) := by
      rw [div_lt_iff₀ hv0_pos] at hx
      linarith
    have h2 : |W x - deriv W x| = |v 0| * Real.exp (-x) := by
      rw [hWmW'_eq x, abs_mul, abs_of_pos (Real.exp_pos _)]
    linarith [hWmW'_bdd x, h2, h1]
  have hWmW' : ∀ x, W x - deriv W x = 0 := fun x => by
    rw [hWmW'_eq x, hv0_zero]; simp
  -- Step 8: combine to get W ≡ 0
  intro x
  have hsum : (W x + deriv W x) + (W x - deriv W x) = 0 := by
    rw [hWW'_zero x, hWmW' x]; ring
  linarith

-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.renewalPower_sum_from_densities
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:48:12.927572+00:00
-- url     : https://prove2.me/submissions/2bfe5c79-c57c-45b5-9016-3b6822a130fe

import Theorems.hex_9b.hex_29.Thm_LoeffenRenaud2010_Bridges_volterra_triangle_fubini
import Theorems.hex_79.hex_90.Thm_LoeffenRenaud2010_Bridges_interval_integral_tsum_of_uniform_bound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Convex.Continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem solution (f g : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (heq : EqOn g f (Ioi 0)) (hg : ContinuousOn g (Ici 0))
    (hF : ∀ n, ContinuousOn (F n) (Ici 0) ∧
      ∀ x ≥ (0 : ℝ), 0 ≤ F n x ∧ F n x ≤ M * M^n * x^n / (n.factorial : ℝ))
    (h0 : ∀ x ≥ (0 : ℝ), F 0 x = g x)
    (hstep : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      F (n+1) x = ∫ y in (0 : ℝ)..x, F n (x-y) * g y) :
    ∀ x ≥ (0 : ℝ), Summable (fun n => LoeffenRenaud2010.renewalPower f n x) ∧
      IntervalIntegrable (fun t => ∑' n, F n t) volume 0 x ∧
      (∑' n, LoeffenRenaud2010.renewalPower f n x) = 1 + ∫ t in (0 : ℝ)..x, ∑' n, F n t := by
  let R := LoeffenRenaud2010.renewalPower f
  have hR : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      R (n+1) x = ∫ t in (0 : ℝ)..x, F n t := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simp only [R, LoeffenRenaud2010.renewalPower, if_pos hx]
      rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      dsimp only
      rw [if_pos (sub_nonneg.mpr hy.2), one_mul, h0 y hy.1.le, heq hy.1]
    | succ n ih =>
      intro x hx
      have hRstep : R (n+1+1) x = ∫ t in (0 : ℝ)..x, R (n+1) (x-t)*f t := by
        exact if_pos hx
      rw [hRstep]
      rw [show (∫ t in (0 : ℝ)..x, F (n+1) t) =
          ∫ t in (0 : ℝ)..x, ∫ y in (0 : ℝ)..t, F n (t-y)*g y from
        intervalIntegral.integral_congr (fun t ht => by
          rw [uIcc_of_le hx] at ht
          exact hstep n t ht.1)]
      rw [LoeffenRenaud2010.Bridges.volterra_triangle_fubini g (F n) x hx hg (hF n).1,
        intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      dsimp only
      rw [ih (x-y) (sub_nonneg.mpr hy.2), heq hy.1]
  intro x hx
  let B (n : ℕ) := M * ((M*x)^n / (n.factorial : ℝ))
  have hB : Summable B := (Real.summable_pow_div_factorial (M*x)).mul_left M
  have hBa (n : ℕ) (y : ℝ) (hy : y ∈ Icc 0 x) : ‖F n y‖ ≤ B n := by
    rw [Real.norm_of_nonneg ((hF n).2 y hy.1).1]
    refine ((hF n).2 y hy.1).2.trans ?_
    dsimp [B]
    rw [mul_pow, ← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 _) (by positivity)) (by positivity)
  have hc : ∀ n, ContinuousOn (F n) (Icc 0 x) := fun n => (hF n).1.mono fun _ hy => hy.1
  have hsRaw := LoeffenRenaud2010.Bridges.interval_integral_tsum_of_uniform_bound 0 x hx F B hB hc hBa
  have hs : HasSum (fun n => R (n+1) x) (∫ t in (0 : ℝ)..x, ∑' n, F n t) := by
    simp_rw [hR _ x hx]
    exact hsRaw
  have hRs : Summable (fun n => R n x) := (summable_nat_add_iff 1).mp hs.summable
  refine ⟨hRs, (continuousOn_tsum hc hB hBa).intervalIntegrable_of_Icc hx, ?_⟩
  rw [hRs.tsum_eq_zero_add, hs.tsum_eq]
  rw [show R 0 x = 1 from if_pos hx]

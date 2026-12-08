-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.interval_integral_tsum_of_uniform_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:50:59.609221+00:00
-- url     : https://prove2.me/submissions/0235f21f-0bfd-4b47-87e0-ee5138d30a6f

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

theorem solution (a b : ℝ) (hab : a ≤ b)
    (F : ℕ → ℝ → ℝ) (B : ℕ → ℝ) (hB : Summable B)
    (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hBound : ∀ n y, y ∈ Icc a b → ‖F n y‖ ≤ B n) :
    HasSum (fun n => ∫ y in a..b, F n y) (∫ y in a..b, ∑' n, F n y) := by
  let I := Icc a b
  have hI : ∀ n, Integrable (F n) (volume.restrict I) :=
    fun n => ((hc n).integrableOn_compact isCompact_Icc).integrable
  have hInt : ∀ n, (∫ y in I, ‖F n y‖) ≤ B n * (b-a) := by
    intro n
    calc
      _ ≤ ∫ _y in I, B n := by
        apply integral_mono_ae (hI n).norm (integrableOn_const (μ := volume) (s := I) isCompact_Icc.measure_ne_top).integrable
        filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with y hy
        exact hBound n y hy
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab, mul_comm]
  have hS : Summable (fun n => ∫ y in I, ‖F n y‖) :=
    (hB.mul_right (b-a)).of_norm_bounded (fun n => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hInt n)
  have H := hasSum_integral_of_summable_integral_norm hI hS
  simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact H

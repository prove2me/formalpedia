-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.tendsto_planePhi_sub_mul_planeSlope_atTop
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:14:05.205367+00:00
-- url     : https://prove2.me/submissions/5a0492f2-9e33-48bd-89dc-04f7ddeaa629

import Definitions.hex_44.hex_6d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_PlaneKernel
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_a8.hex_26.Thm_HlawkaSchatten_powerGradient_mul_self
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Filter
open scoped Topology
private theorem planePhi_sub_mul_planeSlope {p : ℝ} (hp : 2 < p) (t : ℝ) :
    planePhi p t - t * planeSlope p t = (1 + |t| ^ p) ^ (1 / p - 1) := by
  have hp0 : 0 < p := by linarith
  let B := 1 + |t| ^ p
  have hB : 0 < B := by dsimp [B]; positivity
  have he : (|t| ^ (p - 2) * t) * t = |t| ^ p := by
    have h := _root_.HlawkaSchatten.powerGradient_mul_self hp0 t
    unfold _root_.HlawkaSchatten.powerGradient _root_.HlawkaSchatten.powerPotential at h
    calc
      _ = p * (|t| ^ p / p) := h
      _ = _ := by field_simp [hp0.ne']
  have hs : B ^ (1 / p) = B ^ (1 / p - 1) * B := by
    rw [← Real.rpow_add_one hB.ne']
    congr 1
    ring
  unfold planePhi planeSlope
  change B ^ (1 / p) - t * ((|t| ^ (p - 2) * t) * B ^ (1 / p - 1)) = _
  rw [hs]
  calc
    _ = B ^ (1 / p - 1) * (B - (|t| ^ (p - 2) * t) * t) := by ring
    _ = _ := by rw [he]; dsimp [B]; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Filter
open scoped Topology
private theorem plane_base_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ => 1 + |t| ^ p) atTop atTop := by
  have h : Tendsto (fun t : ℝ => 1 + t ^ p) atTop atTop :=
    tendsto_atTop_mono (fun t => by linarith) (tendsto_rpow_atTop hp)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [abs_of_pos ht]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Filter
open scoped Topology
theorem _root_.solution {p : ℝ} (hp : 2 < p) :
    Tendsto (fun t : ℝ => planePhi p t - t * planeSlope p t) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hy : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := (div_lt_one hp0).2 (by linarith)
    linarith
  have h := (tendsto_rpow_neg_atTop hy).comp (plane_base_atTop hp0)
  have hh : Tendsto (fun t : ℝ =>
      (1 + |t| ^ p) ^ (1 / p - 1)) atTop (𝓝 0) := by simpa only [neg_sub, Function.comp_def] using h
  apply hh.congr'
  filter_upwards [] with t
  rw [planePhi_sub_mul_planeSlope hp t]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.scalarBregman_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:14:08.899485+00:00
-- url     : https://prove2.me/submissions/7306a383-ba1d-4337-86a5-65449e43b660

import Definitions.hex_3b.hex_b8.Def_HlawkaDiagonal_v1_Data_FinalSupport_ScalarBregman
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
import Theorems.hex_89.hex_4e.Thm_HlawkaSchatten_convexOn_abs_rpow
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten
open Filter
open scoped Topology
/-- Strict convexity of `|x|^p` gives nonnegativity of its Bregman divergence. -/
theorem _root_.solution {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    0 ≤ scalarBregman p a b := by
  have hSupport :
      p * _root_.HlawkaSchatten.powerGradient p b * (a - b) ≤ |a| ^ p - |b| ^ p := by
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hSlope := (_root_.HlawkaSchatten.convexOn_abs_rpow hp.le).slope_le_of_hasDerivAt
          (Set.mem_univ a) (Set.mem_univ b) hab (hasDerivAt_abs_rpow b hp)
      rw [slope_def_field] at hSlope
      have hMul := (div_le_iff₀ (sub_pos.mpr hab)).mp hSlope
      unfold _root_.HlawkaSchatten.powerGradient
      nlinarith
    · simp
    · have hSlope := (_root_.HlawkaSchatten.convexOn_abs_rpow hp.le).le_slope_of_hasDerivAt
          (Set.mem_univ b) (Set.mem_univ a) hba (hasDerivAt_abs_rpow b hp)
      rw [slope_def_field] at hSlope
      have hMul := (le_div_iff₀ (sub_pos.mpr hba)).mp hSlope
      unfold _root_.HlawkaSchatten.powerGradient
      nlinarith
  rw [show scalarBregman p a b =
      (|a| ^ p - |b| ^ p - p * _root_.HlawkaSchatten.powerGradient p b * (a - b)) / p by
    unfold scalarBregman _root_.HlawkaSchatten.powerPotential
    field_simp [hp.ne']
    ]
  exact div_nonneg (sub_nonneg.mpr hSupport) (zero_lt_one.trans hp).le
end HlawkaDiagonal_v1.HlawkaSchatten

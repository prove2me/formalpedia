-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.scalarEnvelopeRoot_mono_exponent
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:15:33.326617+00:00
-- url     : https://prove2.me/submissions/a5c2ebcc-be00-479d-9326-f107392c4ef7

import Definitions.hex_ca.hex_99.Def_HlawkaDiagonal_v1_Data_FinalSupport_DiagonalConstruction_ScalarBounds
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten.DiagonalConstruction
/-- The same two-point power mean increases with the exponent, including its zero coordinate. -/
theorem _root_.solution {p u x : ℝ} (hp : 0 < p) (hpu : p ≤ u) (hx : 0 ≤ x) :
    scalarEnvelopeRoot p x ≤ scalarEnvelopeRoot u x := by
  let A := (1 + x ^ p) / 2
  let B := (1 + x ^ u) / 2
  have hu : 0 < u := hp.trans_le hpu
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hq : 1 ≤ u / p := (one_le_div hp).mpr hpu
  have hj := (convexOn_rpow hq).2
    (by change (0 : ℝ) ≤ 1; exact zero_le_one)
    (by change (0 : ℝ) ≤ x ^ p; exact Real.rpow_nonneg hx p)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hj
  rw [← Real.rpow_mul hx] at hj
  have he : p * (u / p) = u := by field_simp [hp.ne']
  rw [he] at hj
  have hmeanA : (1 / 2 : ℝ) * 1 + (1 / 2) * x ^ p = A := by dsimp only [A]; ring
  have hmeanB : (1 / 2 : ℝ) * 1 + (1 / 2) * x ^ u = B := by dsimp only [B]; ring
  rw [hmeanA, hmeanB] at hj
  have hj' : A ^ (u / p) ≤ B := hj
  have hpowers : scalarEnvelopeRoot p x ^ u ≤ scalarEnvelopeRoot u x ^ u := by
    unfold scalarEnvelopeRoot
    rw [← Real.rpow_mul hA.le, ← Real.rpow_mul hB.le,
      one_div_mul_cancel hu.ne', Real.rpow_one]
    convert! hj' using 1 <;> ring
  exact (Real.rpow_le_rpow_iff (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _) hu).mp hpowers
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

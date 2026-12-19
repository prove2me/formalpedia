-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.scalarEnvelopeRoot_scaled_inverse
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:21:15.26487+00:00
-- url     : https://prove2.me/submissions/3618353a-57d1-440a-9ba1-e81ca823af49

import Definitions.hex_ca.hex_99.Def_HlawkaDiagonal_v1_Data_FinalSupport_DiagonalConstruction_ScalarBounds
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten.DiagonalConstruction
/-- The original scalar envelope equals the normalized two-coordinate norm. -/
private theorem scalarEnvelopeRoot_eq_two_point_norm {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    scalarEnvelopeRoot p x = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (![1, x] : Fin 2 → ℝ) / (2 : ℝ) ^ (1 / p) := by
  have hn : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (![1, x] : Fin 2 → ℝ) = (1 + x ^ p) ^ (1 / p) := by
    simp [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, Fin.sum_univ_two, Real.norm_eq_abs, abs_of_nonneg hx]
  rw [scalarEnvelopeRoot, hn,
    Real.div_rpow (by positivity : 0 ≤ 1 + x ^ p) (by norm_num : (0 : ℝ) ≤ 2)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten.DiagonalConstruction
/-- The original inverse-input envelope scales to the actual pair(S,1) at the same exponent. -/
theorem _root_.solution {p S : ℝ} (hp : 0 < p) (hS : 0 < S) :
    S * scalarEnvelopeRoot p (1 / S) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (![S, 1] : Fin 2 → ℝ) / (2 : ℝ) ^ (1 / p) := by
  have hv : S • (![1, 1 / S] : Fin 2 → ℝ) = (![S, 1] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, hS.ne']
  have hn := lpNorm_smul hp S (![1, 1 / S] : Fin 2 → ℝ)
  rw [hv, abs_of_pos hS] at hn
  rw [scalarEnvelopeRoot_eq_two_point_norm hp (one_div_pos.mpr hS).le]
  have he := congrArg (fun z : ℝ => z / (2 : ℝ) ^ (1 / p)) hn.symm
  convert! he using 1 <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

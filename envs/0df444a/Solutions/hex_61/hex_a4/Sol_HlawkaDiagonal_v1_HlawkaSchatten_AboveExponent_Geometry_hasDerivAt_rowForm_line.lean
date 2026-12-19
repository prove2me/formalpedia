-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.hasDerivAt_rowForm_line
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:19:43.094016+00:00
-- url     : https://prove2.me/submissions/e8826915-96db-4097-b47e-3b282d3754cc

import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_a6.hex_da.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_AllRow
import Definitions.hex_81.hex_86.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_RowHessian
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem scalarTotal_line (r h : Fin 3 → ℝ) (s : ℝ) :
    scalarTotal (r + s • h) = scalarTotal r + s * scalarTotal h := by
  simp only [scalarTotal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem scalarPair_line (r h : Fin 3 → ℝ) (s : ℝ) (i : Fin 3) :
    scalarPair (r + s • h) i = scalarPair r i + s * scalarPair h i := by
  simp only [scalarPair, scalarTotal_line, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
private theorem hasDerivAt_abs_power_line {p : ℝ} (hp : 2 < p)
    (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => |a + s * b| ^ p)
      (p * _root_.HlawkaSchatten.powerGradient p (a + t * b) * b) t := by
  have hd := (hasDerivAt_abs_rpow (a + t * b) (by linarith : 1 < p)).comp t
    (((hasDerivAt_id t).mul_const b).const_add a)
  simp only [_root_.HlawkaSchatten.powerGradient, id_eq, one_mul] at hd ⊢
  convert! hd using 1; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Filter
open scoped Topology
/-- The actual row form has its first derivative through every scalar zero. -/
theorem _root_.solution {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (X : Fin 3 → Fin n → ℝ)
    (_hx : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i))
    (_hb : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i))
    (_hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) (r h : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rowForm p ell X (r + s • h))
      (p * rowSlope p ell X (r + t • h) h) t := by
  have hi (i : Fin 3) := (hasDerivAt_abs_power_line hp (r i) (h i) t).div_const
    (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i) ^ (p - 1))
  have ht := (hasDerivAt_abs_power_line hp (scalarTotal r) (scalarTotal h) t).div_const
    (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X) ^ (p - 1))
  have hj (i : Fin 3) :=
    (hasDerivAt_abs_power_line hp (scalarPair r i) (scalarPair h i) t).div_const
      (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i) ^ (p - 1))
  have hd := (((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)).const_mul
    (2 - ell)).add (ht.const_mul ell)).sub
      (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hj i))
  simp only [rowForm, rowSlope, scalarTotal_line, scalarPair_line, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hd ⊢
  convert! hd using 1; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

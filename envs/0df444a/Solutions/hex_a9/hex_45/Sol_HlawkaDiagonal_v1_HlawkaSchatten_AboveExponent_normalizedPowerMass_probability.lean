-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.normalizedPowerMass_probability
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:14:12.017211+00:00
-- url     : https://prove2.me/submissions/677077ee-2ec1-4d06-b124-2e4fa08c9e03

import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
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
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Normalized masses form a probability vector, including zero coordinates. -/
theorem _root_.solution {p : ℝ} (hp : 0 < p) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    (∀ i, 0 ≤ normalizedPowerMass p x i) ∧ ∑ i, normalizedPowerMass p x i = 1 := by
  have hN : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x := lpNorm_pos hp hx
  have hNp : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x ^ p := Real.rpow_pos_of_pos hN p
  have hsum : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x ^ p = ∑ i, |x i| ^ p := by
    simpa only [Real.norm_eq_abs] using lpNorm_rpow hp x
  constructor
  · intro i
    exact Real.rpow_nonneg (abs_nonneg _) p
  · calc
      ∑ i, normalizedPowerMass p x i = ∑ i, |x i| ^ p / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x ^ p := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [normalizedPowerMass]
        rw [abs_div, abs_of_pos hN, Real.div_rpow (abs_nonneg _) hN.le p]
      _ = (∑ i, |x i| ^ p) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x ^ p := by rw [Finset.sum_div]
      _ = 1 := by rw [← hsum, div_self hNp.ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

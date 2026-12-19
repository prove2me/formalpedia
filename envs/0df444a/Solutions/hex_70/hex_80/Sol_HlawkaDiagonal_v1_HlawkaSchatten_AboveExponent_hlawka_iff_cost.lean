-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.hlawka_iff_cost
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T21:54:46.554818+00:00
-- url     : https://prove2.me/submissions/a11cb1cc-aa78-4932-9958-f76918c7523f

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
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
import Theorems.hex_03.hex_2d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_pairGapSum_eq_cost
import Theorems.hex_5e.hex_ea.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tripleGap_eq_cost
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {E : Type*} [Add E]
/-- A positive reciprocal constant converts the deficit inequality into a cost bound. -/
theorem _root_.solution (size : E → ℝ) {l : ℝ} (hl : 0 < l) :
    _root_.HlawkaSchatten.HasHlawkaConstant size (1 / l) ↔
      ∀ x y z, pairSizeSum size x y z ≤
        (2 - l) * inputSizeSum size x y z + l * size (x + y + z) := by
  constructor
  · intro h x y z
    have ht := h x y z
    rw [tripleGap_eq_cost, pairGapSum_eq_cost] at ht
    have hd : inputSizeSum size x y z - size (x + y + z) ≤
        (2 * inputSizeSum size x y z - pairSizeSum size x y z) / l := by
      simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using ht
    have hm := (le_div_iff₀ hl).mp hd
    nlinarith
  · intro h x y z
    rw [tripleGap_eq_cost, pairGapSum_eq_cost]
    have hm : (inputSizeSum size x y z - size (x + y + z)) * l ≤
        2 * inputSizeSum size x y z - pairSizeSum size x y z := by
      nlinarith [h x y z]
    have hd := (le_div_iff₀ hl).mpr hm
    simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hd
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

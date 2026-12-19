-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.weighted_ddd_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:33:05.9141+00:00
-- url     : https://prove2.me/submissions/4481969f-5b10-4090-8836-354ad02c17f8

import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open scoped BigOperators
/-- With xyz fixed on the original cell, every coefficient commutes with the SAME length mixture. -/
theorem _root_.solution {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n : ι → Fin 3 → ℝ) (bar xyz : Fin 3 → ℝ) (g : ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j) (j : Fin 4) (i : Fin 3) :
    (∑ v,w v*dddCoefficient (n v) xyz g j i)=dddCoefficient bar xyz g j i := by
  classical
  have hrow (k : Fin 3) (c : ℝ) : (∑ v,w v*(n v k*c))=bar k*c := by
    calc
      _ = (∑ v,w v*n v k)*c := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [hn]
  fin_cases j
  · change (∑ v,w v*(g*xyz i))=g*xyz i
    rw [← Finset.sum_mul,hw,one_mul]
  · exact hrow 0 (if i=0 then g*xyz i else 1-g*xyz i)
  · exact hrow 1 (if i=1 then g*xyz i else 1-g*xyz i)
  · exact hrow 2 (if i=2 then g*xyz i else 1-g*xyz i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

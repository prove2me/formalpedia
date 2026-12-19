-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.weighted_ddd_peak_target
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:55:08.72283+00:00
-- url     : https://prove2.me/submissions/f8292311-bf84-493d-bd11-dc4dd7a10840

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
import Theorems.hex_44.hex_0d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_original_vertex_target_mix
import Theorems.hex_aa.hex_b5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_linear_form_exact
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- All four original target bonuses and all own lengths use the SAME reconstruction. -/
theorem _root_.solution {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (n : ι → Fin 3 → ℝ) (E : ι → Fin 4 → ℝ) (bar : Fin 3 → ℝ) (L : ℝ)
    (hw : (∑ v,w v)=1) (hn : ∀ j,(∑ v,w v*n v j)=bar j) :
    (∑ v,w v*((2-L)*(∑ j,n v j)+L+(∑ j,E v j)))=
      (2-L)*(∑ j,bar j)+L+(∑ j,∑ v,w v*E v j) := by
  have hs : (∑ v,w v*(∑ j,n v j))=∑ j,bar j := by
    simpa only [one_mul] using weighted_linear_form_exact w n bar hn (fun _ => 1)
  have he : (∑ v,w v*(∑ j,E v j))=∑ j,∑ v,w v*E v j := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have h := original_vertex_target_mix w (fun v => ∑ j,n v j) (fun v => ∑ j,E v j) L hw
  rwa [hs,he] at h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

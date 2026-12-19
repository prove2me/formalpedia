-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.continuousOn_secantAverage
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:13:46.458039+00:00
-- url     : https://prove2.me/submissions/d2d15960-0b1e-407e-bc7f-cd1483bc5bdf

import Definitions.hex_8e.hex_5e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_Secant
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
open MeasureTheory
private theorem continuous_secantMeanSlope_comp {α : Type*} [TopologicalSpace α]
    (p v : α → ℝ) (hc : Continuous p) (hv : Continuous v) (hp : ∀ a, 2 < p a) :
    Continuous (fun a => secantMeanSlope (p a) (v a)) := by
  have hi : Continuous (fun a => |v a| ^ p a) :=
    hv.abs.rpow hc (fun a => Or.inr (by linarith [hp a]))
  have hb : Continuous (fun a => (1 + |v a| ^ p a) / 2) :=
    (continuous_const.add hi).div_const 2
  have hr : Continuous (fun a => 1 / p a - 1) :=
    (continuous_const.div hc (fun a => by linarith [hp a])).sub continuous_const
  have ho := hb.rpow hr (fun _ => Or.inl (by positivity))
  have hs : Continuous (fun a => |v a| ^ (p a - 2)) :=
    hv.abs.rpow (hc.sub continuous_const) (fun a => Or.inr (by linarith [hp a]))
  exact ((continuous_const.mul ho).mul hs).mul hv
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open MeasureTheory
/-- Joint continuity in both the exponent and every signed secant endpoint. -/
theorem _root_.solution :
    ContinuousOn (fun z : ℝ × ℝ => secantAverage z.1 z.2) {z | 2 < z.1} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let P := {z : ℝ × ℝ // 2 < z.1}
  have hp : Continuous (fun z : P × ℝ => z.1.val.1) :=
    (continuous_subtype_val.comp continuous_fst).fst
  have hv : Continuous (fun z : P × ℝ => 1 + z.2 * (z.1.val.2 - 1)) :=
    continuous_const.add (continuous_snd.mul
      ((continuous_subtype_val.comp continuous_fst).snd.sub continuous_const))
  have hF : Continuous (fun z : P × ℝ =>
      secantMeanSlope z.1.val.1 (1 + z.2 * (z.1.val.2 - 1))) :=
    continuous_secantMeanSlope_comp _ _ hp hv (fun z => z.1.property)
  have hI : Continuous (fun z : P =>
      ∫ t in (0 : ℝ)..1, secantMeanSlope z.val.1 (1 + t * (z.val.2 - 1))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF 0 1
  exact continuous_const.mul hI
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

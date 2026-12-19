-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_high_curve_bound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:19:06.039744+00:00
-- url     : https://prove2.me/submissions/7d475ecf-20e8-48b6-b281-642c4a5441a1

import Definitions.hex_5f.hex_99.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveHighBounds
import Definitions.hex_28.hex_db.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveValues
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

private theorem first_affine (p : ℝ) :
    reciprocalCurveAffine (19 / 10) (11 / 5) (9457 / 10000) (8627 / 10000) p =
      10111 / 30000 + (17347 / 15000) * (1 / (p - 1)) := by
  norm_num [reciprocalCurveAffine]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem middle_affine (p : ℝ) :
    reciprocalCurveAffine (11 / 5) (13 / 5) (8627 / 10000) (383 / 500) p =
      4683 / 20000 + (138281 / 100000) * (1 / (p - 1)) := by
  norm_num [reciprocalCurveAffine]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem last_affine (p : ℝ) :
    reciprocalCurveAffine (13 / 5) (13 / 4) (383 / 500) (321 / 500) p =
      73 / 500 + (403 / 250) * (1 / (p - 1)) := by
  norm_num [reciprocalCurveAffine]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem high_curve_bound {p low cap : ℝ} (hlow : 2 ≤ low) (hp : low ≤ p - 1)
    (hfirst : low ≤ 11 / 5 → 10111 / 30000 + (17347 / 15000) * (1 / low) ≤ cap)
    (hmiddle : low ≤ 13 / 5 → 4683 / 20000 + (138281 / 100000) * (1 / max low (11 / 5)) ≤ cap)
    (hlast : 73 / 500 + (403 / 250) * (1 / max low (13 / 5)) ≤ cap) :
    actualReciprocalUpperCurve p ≤ cap := by
  have h0 : ¬ p - 1 ≤ 19 / 10 := by linarith only [hlow, hp]
  have hlow0 : 0 < low := by linarith only [hlow]
  have hinv := one_div_le_one_div_of_le hlow0 hp
  by_cases h1 : p - 1 ≤ 11 / 5
  · rw [actualReciprocalUpperCurve, if_neg h0, if_pos h1, first_affine]
    have hbound := hfirst (hp.trans h1)
    linarith only [hbound, hinv]
  by_cases h2 : p - 1 ≤ 13 / 5
  · rw [actualReciprocalUpperCurve, if_neg h0, if_neg h1, if_pos h2, middle_affine]
    have hmax : max low (11 / 5) ≤ p - 1 := max_le hp (lt_of_not_ge h1).le
    have hpos : 0 < max low (11 / 5) := hlow0.trans_le (le_max_left _ _)
    have hinv' := one_div_le_one_div_of_le hpos hmax
    have hbound := hmiddle (hp.trans h2)
    linarith only [hbound, hinv']
  · rw [actualReciprocalUpperCurve, if_neg h0, if_neg h1, if_neg h2, last_affine]
    have hmax : max low (13 / 5) ≤ p - 1 := max_le hp (lt_of_not_ge h2).le
    have hpos : 0 < max low (13 / 5) := hlow0.trans_le (le_max_left _ _)
    have hinv' := one_div_le_one_div_of_le hpos hmax
    linarith only [hlast, hinv']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- All original six row bounds follow from the actual affine reciprocal curve. -/
theorem _root_.solution (row : Fin 6) {p : ℝ}
    (hp : (oneTHighLower row : ℝ) ≤ p - 1) :
    actualReciprocalUpperCurve p ≤ (oneTHighReciprocal row : ℝ) := by
  apply high_curve_bound (low := (oneTHighLower row : ℝ)) ?_ hp
  all_goals fin_cases row <;> norm_num [oneTHighLower, oneTHighReciprocal]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

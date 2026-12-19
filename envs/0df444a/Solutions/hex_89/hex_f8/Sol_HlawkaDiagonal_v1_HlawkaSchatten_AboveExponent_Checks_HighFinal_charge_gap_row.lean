-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal.charge_gap_row
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:24:59.193103+00:00
-- url     : https://prove2.me/submissions/3b430c38-d39f-467a-a865-26a868ddcb69

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_9a.hex_15.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherChargeData
import Definitions.hex_d6.hex_93.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherChargeSoundness
import Definitions.hex_7d.hex_ab.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeCoverage
import Definitions.hex_82.hex_a6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodes
import Definitions.hex_5f.hex_99.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveHighBounds
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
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
import Theorems.hex_8a.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_certificate_batch_001
import Theorems.hex_c5.hex_18.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_rootFence_nonnegative_rat_sound
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem all_charge_gap_checks : chargeGaps.all chargeGapCheck = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal.certificate_batch_001).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower
/-- Each original fixed symmetric-gap lower has its actual real-power meaning. -/
private theorem charge_gap_endpoint (row : Fin 6) :
    let R := chargeGapAt row
    (R.D : ℝ) ≤ (2 - (R.x : ℝ)) ^ (R.q : ℝ) + (R.x : ℝ) ^ (R.q : ℝ) - 2 := by
  let R := chargeGapAt row
  have hm : R ∈ chargeGaps := by fin_cases row <;> simp [R, chargeGapAt, chargeGaps]
  have hc := (List.all_eq_true.mp all_charge_gap_checks) R hm
  rcases Bool.and_eq_true_iff.mp hc with ⟨hfirst, hlow⟩
  rcases Bool.and_eq_true_iff.mp hfirst with ⟨hg, hhigh⟩
  have hd : 0 ≤ R.x ∧ R.x ≤ 1 ∧ 1 ≤ R.q ∧ 2 + R.D ≤ R.high.lo + R.low.lo :=
    of_decide_eq_true hg
  have hq : 0 ≤ R.q := zero_le_one.trans hd.2.2.1
  have ha := (rootFence_nonnegative_rat_sound hq hhigh
    (show Contains (RatBounds.point (2 - R.x)) ((2 - R.x : ℚ) : ℝ) from ⟨le_rfl, le_rfl⟩)).1
  have hb := (rootFence_nonnegative_rat_sound hq hlow
    (show Contains (RatBounds.point R.x) (R.x : ℝ) from ⟨le_rfl, le_rfl⟩)).1
  have hsum : (2 : ℝ) + (R.D : ℝ) ≤ (R.high.lo : ℝ) + (R.low.lo : ℝ) := by
    exact_mod_cast hd.2.2.2
  push_cast at ha
  dsimp only
  linarith only [ha, hb, hsum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
open HlawkaSchatten.BelowExponent.Vertex
open RationalInterval RationalPower
/-- The six original endpoint gaps are expressed in their actual table parameters. -/
theorem _root_.solution (row : Fin 6) :
    let P := parameterAt row
    let E := (oneTHighReciprocal row : ℝ)
    (P.D : ℝ) ≤ (2 - E) ^ (1 + 1 / (P.U : ℝ)) + E ^ (1 + 1 / (P.U : ℝ)) - 2 := by
  have h := charge_gap_endpoint row
  convert! h using 1; fin_cases row <;>
    norm_num [chargeGapAt, chargeGaps, parameterAt, parameters, oneTHighReciprocal]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal

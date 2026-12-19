-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.high_complementary_input_sum_gt
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:35:52.812302+00:00
-- url     : https://prove2.me/submissions/866147f8-fed9-4cf1-a816-65f369cc1ae6

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_28.hex_db.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveValues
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
import Theorems.hex_6f.hex_6d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_input_sum_smoothness_reserve
import Theorems.hex_22.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_upperCurve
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
/-- Original length/corner.txt: the SAME upper curve has delta>s/25 for 3<=p<=17/4. -/
private theorem reciprocalUpperCurve_high_gap {p : ℝ} (hp3 : 3 ≤ p) (hp4 : p ≤ 17/4) :
    (p-1)/25 < 1-actualReciprocalUpperCurve p := by
  have hs : 0 < p-1 := by linarith only [hp3]
  have h0 : ¬ p-1 ≤ 19/10 := by linarith only [hp3]
  by_cases h1 : p-1 ≤ 11/5
  · have he : reciprocalCurveAffine (19/10) (11/5) (9457/10000) (8627/10000) p =
        10111/30000+(17347/15000)/(p-1) := by
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, reciprocalCurveAffine]; ring
    rw [actualReciprocalUpperCurve, if_neg h0, if_pos h1, he]
    have hprod : 0 ≤ (p-1-2)*(11/5-(p-1)) :=
      mul_nonneg (by linarith only [hp3]) (sub_nonneg.mpr h1)
    have hdiv : (17347/15000:ℝ)/(p-1) < 1-(p-1)/25-10111/30000 := by
      apply (div_lt_iff₀ hs).mpr
      nlinarith only [hp3, h1, hprod]
    linarith only [hdiv]
  by_cases h2 : p-1 ≤ 13/5
  · have he : reciprocalCurveAffine (11/5) (13/5) (8627/10000) (383/500) p =
        4683/20000+(138281/100000)/(p-1) := by
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, reciprocalCurveAffine]; ring
    rw [actualReciprocalUpperCurve, if_neg h0, if_neg h1, if_pos h2, he]
    have hprod : 0 ≤ (p-1-11/5)*(13/5-(p-1)) :=
      mul_nonneg (by linarith only [h1]) (sub_nonneg.mpr h2)
    have hdiv : (138281/100000:ℝ)/(p-1) < 1-(p-1)/25-4683/20000 := by
      apply (div_lt_iff₀ hs).mpr
      nlinarith only [h1, h2, hprod]
    linarith only [hdiv]
  · have he : reciprocalCurveAffine (13/5) (13/4) (383/500) (321/500) p =
        73/500+(403/250)/(p-1) := by
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, reciprocalCurveAffine]; ring
    rw [actualReciprocalUpperCurve, if_neg h0, if_neg h1, if_neg h2, he]
    have hprod : 0 ≤ (p-1-13/5)*(13/4-(p-1)) :=
      mul_nonneg (by linarith only [h2]) (by linarith only [hp4])
    have hdiv : (403/250:ℝ)/(p-1) < 1-(p-1)/25-73/500 := by
      apply (div_lt_iff₀ hs).mpr
      nlinarith only [h2, hp4, hprod]
    linarith only [hdiv]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The original smoothness reserve and actual checked curve pay the high input-sum guard. -/
private theorem SharpTriple.high_input_sum_reserve {p : ℝ} (hp : criticalExponent < p)
    (hp3 : 3 ≤ p) (hp4 : p ≤ 17/4) (Y : SharpTriple p) :
    (4/25:ℝ) < inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)-1 := by
  have hs : 0 < p-1 := by linarith only [hp3]
  have hu := sharpReciprocal_le_upperCurve hp hp4
  have hg := reciprocalUpperCurve_high_gap hp3 hp4
  have hr := (Y.input_sum_smoothness_reserve hp).2.2
  have hd : (p-1)/25 < 1-sharpReciprocal p := by linarith only [hu, hg]
  have hf : (4/25:ℝ) < 4*(1-sharpReciprocal p)/(p-1) := by
    apply (lt_div_iff₀ hs).mpr
    linarith only [hd]
  exact hf.trans hr
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Every complementary pair is above the original .16 high guard, without any column premise. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (hp3 : 3 ≤ p) (hp4 : p ≤ 17/4) (Y : SharpTriple p) (i : Fin 3) :
    (4/25:ℝ) < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext i)) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev i)) := by
  have hr := Y.high_input_sum_reserve hp hp3 hp4
  have hn := Y.input_le_one i
  have he : inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2) =
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext i)) +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev i)) := by
    fin_cases i <;> simp [inputSizeSum, projectionNext, projectionPrev] <;> ring
  rw [he] at hr
  linarith only [hr, hn]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

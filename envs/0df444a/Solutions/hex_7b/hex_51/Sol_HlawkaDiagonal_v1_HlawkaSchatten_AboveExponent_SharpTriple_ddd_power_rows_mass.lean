-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.ddd_power_rows_mass
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:34:21.004846+00:00
-- url     : https://prove2.me/submissions/ac3aa078-e209-41b3-9ded-775d15c3d8dc

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_ce.hex_5b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_DDDActualRows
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
import Theorems.hex_60.hex_98.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_input_unit_power_sum
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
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
open scoped BigOperators
private theorem head_ratio_power {p a d : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hd : 0 < d) :
    d ^ p * ((a / d) ^ (p - 1)) ^ (p / (p - 1)) = a ^ p := by
  have hconj : (p - 1) * (p / (p - 1)) = p := by
    field_simp [(sub_pos.mpr hp).ne']
  rw [← Real.rpow_mul (div_nonneg ha hd.le), hconj, Real.div_rpow ha hd.le]
  field_simp [(Real.rpow_pos_of_pos hd p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open scoped BigOperators
/-- Each of the four angular rows has exactly the same actual unit mass. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hd : ∀ i, 0 < Y.pairUnit i i) (h : Fin 4) :
    ∑ i, Y.pairUnit i i ^ p * Y.dddPowerRows h i ^ (p / (p - 1)) = 1 := by
  have hp1 : 1 < p := by linarith only [two_lt_criticalExponent, hp]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have ht : (∑ i : Fin 3, stationarityTotal Y.inputs i ^ p) = 1 := by
    have hh := lpNorm_rpow hp0 (stationarityTotal Y.inputs)
    rw [Y.total_one, Real.one_rpow] at hh
    simpa only [Real.norm_eq_abs, abs_of_pos (hw _)] using hh.symm
  have hi (j : Fin 3) : (∑ i : Fin 3, |Y.inputUnit j i| ^ p) = 1 :=
    Y.input_unit_power_sum hp0 j
  fin_cases h
  · change (∑ i : Fin 3, Y.pairUnit i i ^ p *
      ((stationarityTotal Y.inputs i / Y.pairUnit i i) ^ (p - 1)) ^ (p / (p - 1))) = 1
    simp_rw [head_ratio_power hp1 (hw _).le (hd _)]
    exact ht
  · change (∑ i : Fin 3, Y.pairUnit i i ^ p *
      ((|Y.inputUnit 0 i| / Y.pairUnit i i) ^ (p - 1)) ^ (p / (p - 1))) = 1
    simp_rw [head_ratio_power hp1 (abs_nonneg _) (hd _)]
    exact hi 0
  · change (∑ i : Fin 3, Y.pairUnit i i ^ p *
      ((|Y.inputUnit 1 i| / Y.pairUnit i i) ^ (p - 1)) ^ (p / (p - 1))) = 1
    simp_rw [head_ratio_power hp1 (abs_nonneg _) (hd _)]
    exact hi 1
  · change (∑ i : Fin 3, Y.pairUnit i i ^ p *
      ((|Y.inputUnit 2 i| / Y.pairUnit i i) ^ (p - 1)) ^ (p / (p - 1))) = 1
    simp_rw [head_ratio_power hp1 (abs_nonneg _) (hd _)]
    exact hi 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

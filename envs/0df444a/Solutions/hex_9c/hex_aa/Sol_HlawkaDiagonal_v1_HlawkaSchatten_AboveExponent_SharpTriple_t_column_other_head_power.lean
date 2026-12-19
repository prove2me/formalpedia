-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.t_column_other_head_power
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:54:32.054144+00:00
-- url     : https://prove2.me/submissions/0690976f-cac0-49ab-a1b2-6cafc908e137

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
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
import Theorems.hex_36.hex_e5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_pair_unit_power_sum
import Theorems.hex_ec.hex_13.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_input_order
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_cd.hex_87.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_add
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
private theorem pair_vector {p : ℝ} (Y : SharpTriple p) (i : Fin 3) :
    stationarityPair Y.inputs i = Y.inputs (projectionNext i) + Y.inputs (projectionPrev i) := by
  ext m
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  fin_cases i <;> simp [stationarityTotal, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Every actual pair at a T column dominates that column's least normalized input. -/
private theorem SharpTriple.t_column_pair_ge_least_input {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m) (j : Fin 3) :
    Y.inputUnit i m ≤ Y.pairUnit j m := by
  have hp1 : 1 < p := by linarith only [two_lt_criticalExponent, hp]
  have hu : 0 < Y.inputUnit i m := div_pos (hT.1 i) (Y.input_pos i)
  have hn := Y.t_column_input_order hp i m hT (projectionNext j)
  have hv := Y.t_column_input_order hp i m hT (projectionPrev j)
  have htriangle : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs j) ≤
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext j)) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev j)) := by
    rw [pair_vector]
    exact lpNorm_add hp1.le _ _
  have hpair : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs j) * Y.pairUnit j m =
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext j)) * Y.inputUnit (projectionNext j) m +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev j)) * Y.inputUnit (projectionPrev j) m := by
    unfold SharpTriple.pairUnit SharpTriple.inputUnit
    rw [mul_div_cancel₀ _ (Y.pair_pos j).ne',
      mul_div_cancel₀ _ (Y.input_pos (projectionNext j)).ne',
      mul_div_cancel₀ _ (Y.input_pos (projectionPrev j)).ne', pair_vector]
    rfl
  have h1 := mul_le_mul_of_nonneg_left hn (Y.input_pos (projectionNext j)).le
  have h2 := mul_le_mul_of_nonneg_left hv (Y.input_pos (projectionPrev j)).le
  have h3 := mul_le_mul_of_nonneg_right htriangle hu.le
  apply (mul_le_mul_iff_right₀ (Y.pair_pos j)).mp
  nlinarith only [hpair, h1, h2, h3]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The same T input pays the common head loss for each other actual pair row. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i : Fin 3) (hT : Y.IsTColumn i i)
    (j : Fin 3) (hji : j ≠ i) (hdj : 0 < Y.pairUnit j j) :
    Y.pairUnit j j ^ p ≤ 1 - |Y.inputUnit i i| ^ p := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hu : 0 < Y.inputUnit i i := div_pos (hT.1 i) (Y.input_pos i)
  have hge := Y.t_column_pair_ge_least_input hp i i hT j
  have hgpos : 0 < Y.pairUnit j i := hu.trans_le hge
  have hpow := Real.rpow_le_rpow hu.le hge hp0.le
  have hs := Y.pair_unit_power_sum hp0 j
  have hsum : |Y.pairUnit j j| ^ p + |Y.pairUnit j i| ^ p ≤ 1 := by
    have ht := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({j, i} : Finset (Fin 3)) ⊆ Finset.univ from Finset.subset_univ _)
      (fun m _ _ => Real.rpow_nonneg (abs_nonneg (Y.pairUnit j m)) p)
    rw [hs] at ht
    simpa only [Finset.sum_pair hji, add_comm] using ht
  rw [abs_of_pos hdj, abs_of_pos hgpos] at hsum
  rw [abs_of_pos hu]
  linarith only [hpow, hsum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

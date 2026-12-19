-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.exists_finite_physical_normalization
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T05:22:52.057479+00:00
-- url     : https://prove2.me/submissions/07673967-3297-4a40-a8e0-60d306656582

import Definitions.hex_e4.hex_80.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_CyclicCoordinates
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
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
import Theorems.hex_45.hex_a7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_all_d_normalization
import Theorems.hex_4d.hex_4b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_own_norm_gt_floor38
import Theorems.hex_d7.hex_df.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_pair_off_diagonal_norm_lt_cap68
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
private theorem pairOffNorm_cyclicCoordinates_eq_two (p : ℝ) (i : Fin 3) (v : Fin 3 → ℝ) :
    pairOffNorm p (cyclicCoordinates i v) =
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (![v (projectionNext i), v (projectionPrev i)] : Fin 2 → ℝ) := by
  simp [pairOffNorm, cyclicCoordinates, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm, Fin.sum_univ_two, Real.norm_eq_abs]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem SharpTriple.actual_pairOffNorm_lt_cap68 {p : ℝ}
    (hp : criticalExponent < p) (hpTop : p ≤ 17 / 4) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hD : ∀ m, Y.IsDColumn m m)
    (i : Fin 3) :
    pairOffNorm p (cyclicCoordinates i
      (fun m => stationarityPair Y.inputs i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i))) <
      (17 / 25 : ℝ) := by
  simpa only [pairOffNorm_cyclicCoordinates_eq_two, SharpTriple.pairUnit] using
    Y.pair_off_diagonal_norm_lt_cap68 hp hpTop hw hD i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
theorem _root_.solution {p : ℝ}
    (hp : criticalExponent < p) (hpTop : p ≤ 17 / 4) (X : SharpTriple p) :
    ∃ Y : SharpTriple p,
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i)) ∧
      (∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i) =
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs i)) ∧
      (∀ i, (19 / 50 : ℝ) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i)) ∧
      (∀ i, Y.inputs i i ≤ 0) ∧
      (∀ i m, m ≠ i → 0 ≤ Y.inputs i m) ∧
      (∀ m, 0 ≤ stationarityTotal Y.inputs m) ∧
      (∀ i, 0 < stationarityPair Y.inputs i i) ∧
      ∀ i, pairOffNorm p (cyclicCoordinates i
        (fun m => stationarityPair Y.inputs i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i))) ≤
        (17 / 25 : ℝ) := by
  obtain ⟨Y, hn, hb, hw, hD, hdiag, hoff, hhead⟩ :=
    X.exists_all_d_normalization hp hpTop
  refine ⟨Y, hn, hb, ?_, hdiag, hoff, (fun m => (hw m).le), hhead, ?_⟩
  · intro i
    rw [hn i]
    exact (X.own_norm_gt_floor38 hp hpTop i).le
  · intro i
    exact (Y.actual_pairOffNorm_lt_cap68 hp hpTop hw hD i).le
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

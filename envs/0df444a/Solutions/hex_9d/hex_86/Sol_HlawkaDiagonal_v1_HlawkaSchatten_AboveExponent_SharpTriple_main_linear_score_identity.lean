-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.main_linear_score_identity
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:29:31.214995+00:00
-- url     : https://prove2.me/submissions/125d93f6-d868-4d8f-9ac4-fbdf30544e31

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_00.hex_23.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportIdentity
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
import Theorems.hex_fa.hex_67.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_lengths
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
/-- Each original common linear column score is exactly its own actual pair length. -/
private theorem SharpTriple.main_column_linear_identity {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (theta : Fin 3 → ℝ) (hw : ∀ m, 0 < stationarityTotal Y.inputs m)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2) (i : Fin 3) :
    Y.mainColumnLinearScore theta i = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i) := by
  have h0 := Y.column_head_lengths hp 0 0 false (hw 0) hD0 (by simp)
  have h1 := Y.column_head_lengths hp 1 1 false (hw 1) hD1 (by simp)
  have h2 := Y.column_head_lengths hp 2 2 true (hw 2) hT (fun _ => hhead)
  change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 0) = Y.columnTotalRatio 0 0 +
      (1 : ℝ) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0) * Y.columnAbsRatio 0 0 0 ∧
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 0) =
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) * Y.columnAbsRatio 0 0 1 +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) * Y.columnAbsRatio 0 0 2 at h0
  change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 1) = Y.columnTotalRatio 1 1 +
      (1 : ℝ) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) * Y.columnAbsRatio 1 1 1 ∧
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 1) =
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) * Y.columnAbsRatio 1 1 2 +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0) * Y.columnAbsRatio 1 1 0 at h1
  change _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 2) = Y.columnTotalRatio 2 2 +
      (-1 : ℝ) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) * Y.columnAbsRatio 2 2 2 ∧
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 2) =
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0) * Y.columnAbsRatio 2 2 0 +
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) * Y.columnAbsRatio 2 2 1 at h2
  simp only [one_mul, neg_one_mul] at h0 h1 h2
  fin_cases i
  · simp [SharpTriple.mainColumnLinearScore, Fin.sum_univ_three]
    linear_combination -(theta 0 * h0.1 + (1 - theta 0) * h0.2)
  · simp [SharpTriple.mainColumnLinearScore, Fin.sum_univ_three]
    linear_combination -(theta 1 * h1.1 + (1 - theta 1) * h1.2)
  · simp [SharpTriple.mainColumnLinearScore, Fin.sum_univ_three]
    linear_combination -(theta 2 * h2.1 + (1 - theta 2) * h2.2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Summing the SAME actual columns retains exactly the actual pair-norm sum. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (theta : Fin 3 → ℝ) (hw : ∀ m, 0 < stationarityTotal Y.inputs m)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2) :
    (∑ i, Y.mainColumnLinearScore theta i) = ∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs i) := by
  apply Finset.sum_congr rfl
  intro i _
  exact Y.main_column_linear_identity hp theta hw hD0 hD1 hT hhead i
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

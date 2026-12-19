-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.ddd_comparable_angular_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:58:14.373941+00:00
-- url     : https://prove2.me/submissions/49a689dd-21c5-4f5c-9bd6-7b4505c8b61f

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_ce.hex_5b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_DDDActualRows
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
import Theorems.hex_4f.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_dominance
import Theorems.hex_b5.hex_aa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_ddd_total_entry_le_two
import Theorems.hex_f3.hex_97.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_ddd_total_sum_lt_five_halves
import Theorems.hex_ff.hex_8b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_comparable_angular_nonneg
import Theorems.hex_fa.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_three_entry_positive_excess_le_one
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
/-- Original peak total-row positive excess is paid at the SAME actual triple. -/
private theorem SharpTriple.ddd_total_positive_excess_le_one {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i)
    (hD : ∀ i,Y.IsDColumn i i) : (∑ i,max (Y.dddPowerRows 0 i-1) 0) ≤ 1 := by
  have hy (i : Fin 3) : 0 ≤ Y.dddPowerRows 0 i := by
    have hd := (Y.d_column_dominance hp i i (hw i) (hD i)).1
    change 0 ≤ (stationarityTotal Y.inputs i/Y.pairUnit i i)^(p-1)
    exact Real.rpow_nonneg (div_nonneg (hw i).le hd.le) _
  apply three_entry_positive_excess_le_one _ hy (Y.ddd_total_entry_le_two hp hw hD)
  have hs := Y.ddd_total_sum_lt_five_halves hp hw hD
  linarith only [hs]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
open scoped BigOperators
/-- Original peak inequality(P) has no actual-mass, floor or peak oracle. -/
theorem _root_.solution {p r : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i)
    (hD : ∀ i,Y.IsDColumn i i) (u : Fin 3 → ℝ) (hr : 0 ≤ r)
    (hu0 : ∀ i,r ≤ u i) (hu1 : ∀ i,u i ≤ (3/2)*r) :
    0 ≤ ∑ i,u i*(1-Y.dddPowerRows 0 i) :=
  comparable_angular_nonneg _ u hr hu0 hu1
    (Y.ddd_total_positive_excess_le_one hp hw hD)
    (Y.ddd_total_sum_lt_five_halves hp hw hD).le
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.main_total_row_budget
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T01:13:53.172771+00:00
-- url     : https://prove2.me/submissions/060f07c2-0a81-43b2-baff-a55584a850f7

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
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
import Theorems.hex_4f.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_dominance
import Theorems.hex_51.hex_ff.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_head_power_domains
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
private theorem head_pos {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hlabel : ∀ m, Y.HasColumnLabel m m)
    (hhead : ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m)
    (m : Fin 3) : 0 < Y.pairUnit m m := by
  rcases hlabel m with hd | ht
  · exact (Y.d_column_dominance hp m m (hw m) hd).1
  · exact (hw m).trans (hhead m ht)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem capped_row {p : ℝ} (hp : 0 < p) (v d : Fin 3 → ℝ)
    (hd : ∀ m, 0 < d m) (hd1 : ∀ m, d m ^ p ≤ 1)
    (hunit : (∑ m, |v m| ^ p) = 1) :
    1 ≤ ∑ m, min 1 ((|v m| / d m) ^ p) := by
  have hbound (m : Fin 3) : |v m| ^ p ≤ min 1 ((|v m| / d m) ^ p) := by
    have h1 := Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (v j)) p)
      (Finset.mem_univ m)
    rw [hunit] at h1
    refine le_min h1 ?_
    rw [Real.div_rpow (abs_nonneg _) (hd m).le]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (hd m) p)).mpr
    have hh := mul_le_mul_of_nonneg_left (hd1 m) (Real.rpow_nonneg (abs_nonneg (v m)) p)
    simpa only [mul_one] using hh
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hbound m)
  rw [hunit] at hs
  exact hs
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The SAME actual total row pays its original capped power budget, including ratios above one. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) (Y : SharpTriple p)
    (hw : ∀ m, 0 < stationarityTotal Y.inputs m) (hlabel : ∀ m, Y.HasColumnLabel m m)
    (hhead : ∀ m, Y.IsTColumn m m → stationarityTotal Y.inputs m < Y.pairUnit m m) :
    1 ≤ ∑ m, min 1 (Y.columnTotalRatio m m ^ p) := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hd := head_pos hp Y hw hlabel hhead
  have hunit : (∑ m, |stationarityTotal Y.inputs m| ^ p) = 1 := by
    have hh := lpNorm_rpow hp0 (stationarityTotal Y.inputs)
    rw [Y.total_one, Real.one_rpow] at hh
    simpa only [Real.norm_eq_abs] using hh.symm
  have h := capped_row hp0 (stationarityTotal Y.inputs) (fun m => Y.pairUnit m m) hd
    (fun m => (Y.head_power_domains hp0 m (hd m)).2) hunit
  simpa only [SharpTriple.columnTotalRatio, abs_of_pos (hw _)] using h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

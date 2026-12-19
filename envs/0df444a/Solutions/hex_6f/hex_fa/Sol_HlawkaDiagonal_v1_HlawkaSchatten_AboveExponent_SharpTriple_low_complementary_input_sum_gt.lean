-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.low_complementary_input_sum_gt
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:28:01.389481+00:00
-- url     : https://prove2.me/submissions/dbee089c-833e-4c42-b884-2737df1e40de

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
import Theorems.hex_db.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_at_most_one_t_column
import Theorems.hex_43.hex_8c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_reindexed
import Theorems.hex_c6.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_short_pair_gt_four_twenty_fifths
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
/-- Every complementary actual input-length sum exceeds the original .16 low corner cutoff. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (X : SharpTriple p)
    (hw : ∀ m : Fin 3, 0 < stationarityTotal X.inputs m)
    (hlabel : ∀ m : Fin 3, X.HasColumnLabel m m)
    (hhead : ∀ m : Fin 3, X.IsTColumn m m → stationarityTotal X.inputs m < X.pairUnit m m)
    (i : Fin 3) :
    (4 / 25 : ℝ) < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (projectionNext i)) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (projectionPrev i)) := by
  classical
  have hatmost := X.at_most_one_t_column hp hw hlabel
  have hchoose : ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ X.IsDColumn (e 1) (e 1) := by
    let e0 : Equiv.Perm (Fin 3) := Equiv.swap 0 i
    have he0 : e0 0 = i := by simp only [e0, Equiv.swap_apply_left]
    rcases hlabel (e0 1) with hd | ht
    · exact ⟨e0, he0, hd⟩
    · have hd2 : X.IsDColumn (e0 2) (e0 2) := by
        rcases hlabel (e0 2) with hd2 | ht2
        · exact hd2
        · have he := e0.injective (hatmost (e0 1) (e0 2) ht ht2)
          exact False.elim ((by decide : (1 : Fin 3) ≠ 2) he)
      refine ⟨(Equiv.swap (1 : Fin 3) 2).trans e0, ?_, ?_⟩
      · have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
        simpa only [Equiv.trans_apply, hs0] using he0
      · simpa only [Equiv.trans_apply, Equiv.swap_apply_left] using hd2
  obtain ⟨e, he0, heD⟩ := hchoose
  obtain ⟨Y, hYi, hYn, hYb, hYp, hYt, hYD, hYT⟩ := X.exists_reindexed e
  have hyw (m : Fin 3) : 0 < stationarityTotal Y.inputs m := by
    rw [hYt]
    exact hw (e m)
  have hyl (m : Fin 3) : Y.HasColumnLabel m m := by
    rcases hlabel (e m) with hd | ht
    · exact Or.inl ((hYD m m).mpr hd)
    · exact Or.inr ((hYT m m).mpr ht)
  have hyh (m : Fin 3) (ht : Y.IsTColumn m m) :
      stationarityTotal Y.inputs m < Y.pairUnit m m := by
    rw [hYt, hYp]
    exact hhead (e m) ((hYT m m).mp ht)
  have hyD : Y.IsDColumn 1 1 := (hYD 1 1).mpr heD
  have hsmall : (4 / 25 : ℝ) < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) := by
    rcases hyl 0 with hd0 | ht0
    · rcases hyl 2 with hd2 | ht2
      · exact Y.short_pair_gt_four_twenty_fifths hp hp3 false false hyw hd0 (by simp)
          hyD hd2 (by simp) (by simp)
      · exact Y.short_pair_gt_four_twenty_fifths hp hp3 false true hyw hd0 (by simp)
          hyD ht2 (fun _ => hyh 2 ht2) (by simp)
    · rcases hyl 2 with hd2 | ht2
      · exact Y.short_pair_gt_four_twenty_fifths hp hp3 true false hyw ht0 (fun _ => hyh 0 ht0)
          hyD hd2 (by simp) (fun _ => rfl)
      · have he := Y.at_most_one_t_column hp hyw hyl 0 2 ht0 ht2
        exact False.elim ((by decide : (0 : Fin 3) ≠ 2) he)
  have hsum : (∑ j : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) = ∑ j : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs j) := by
    simp_rw [hYn]
    exact Equiv.sum_comp e (fun j => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs j))
  have hn0 : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i) := by rw [hYn, he0]
  have hcyc : (∑ j : Fin 3, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs j)) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i) +
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (projectionNext i)) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs (projectionPrev i)) := by
    fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
  simp only [Fin.sum_univ_three] at hsum hcyc
  linarith only [hsmall, hsum, hcyc, hn0]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

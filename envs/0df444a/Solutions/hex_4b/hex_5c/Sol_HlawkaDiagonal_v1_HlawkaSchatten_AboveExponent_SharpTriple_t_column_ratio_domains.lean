-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.t_column_ratio_domains
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:55:28.754998+00:00
-- url     : https://prove2.me/submissions/81b34648-2d82-42f2-ab58-cc1221dd96f3

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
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
import Theorems.hex_0e.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_stationarity
import Theorems.hex_ec.hex_13.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_input_order
import Theorems.hex_d7.hex_ee.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_nonlabel_pair_lt_total
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_92.hex_ff.Thm_HlawkaSchatten_powerGradient_eq_signedPower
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
private theorem pair_entries {p : ℝ} (Y : SharpTriple p) (i m : Fin 3) :
    stationarityPair Y.inputs i m =
      Y.inputs (projectionNext i) m + Y.inputs (projectionPrev i) m := by
  have ht : stationarityTotal Y.inputs m = ∑ r, Y.inputs r m := by
    simp only [stationarityTotal, Finset.sum_apply]
  change stationarityTotal Y.inputs m - Y.inputs i m = _
  rw [ht]
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem grad_pos (p x : ℝ) (hx : 0 < x) : _root_.HlawkaSchatten.powerGradient p x = x ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Every input at a T column is at most its original actual selected pair head. -/
private theorem SharpTriple.t_column_inputs_le_head {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn i m) (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) (j : Fin 3) :
    Y.inputUnit j m ≤ Y.pairUnit i m := by
  let s := p - 1
  let ell := sharpReciprocal p
  let A := 2 - ell
  let W := stationarityTotal Y.inputs m
  let d := Y.pairUnit i m
  have hs : 0 < s := by dsimp only [s]; linarith only [two_lt_criticalExponent, hp]
  have hl := sharpReciprocal_pos_and_lt_one hp
  have hA : 0 < A := by dsimp only [A, ell]; linarith only [hl.2]
  have hd : 0 < d := hw.trans hhead
  have hU (r : Fin 3) : 0 < Y.inputUnit r m := div_pos (hT.1 r) (Y.input_pos r)
  have hB (r : Fin 3) : 0 < Y.pairUnit r m := by
    unfold SharpTriple.pairUnit
    rw [pair_entries]
    exact div_pos (add_pos (hT.1 _) (hT.1 _)) (Y.pair_pos r)
  have hmax (r : Fin 3) : Y.pairUnit r m ^ s ≤ d ^ s :=
    Real.rpow_le_rpow (hB r).le (hT.2 r) hs.le
  have hnonlabel (r : Fin 3) (hr : r ≠ i) : Y.pairUnit r m ^ s ≤ W ^ s :=
    Real.rpow_le_rpow (hB r).le (Y.t_column_nonlabel_pair_lt_total hp i r m hw hT hr).le hs.le
  have hsum : Y.pairUnit (projectionNext j) m ^ s + Y.pairUnit (projectionPrev j) m ^ s ≤
      d ^ s + W ^ s := by
    by_cases hn : projectionNext j = i
    · have hpn : projectionPrev j ≠ i := by
        intro hh
        have heq : projectionNext j = projectionPrev j := hn.trans hh.symm
        have hne : projectionNext j ≠ projectionPrev j := by fin_cases j <;> decide
        exact hne heq
      exact add_le_add (hmax _) (hnonlabel _ hpn)
    · exact (add_le_add (hnonlabel _ hn) (hmax _)).trans_eq (add_comm _ _)
  have hW := Real.rpow_le_rpow hw.le hhead.le hs.le
  have hweighted := mul_le_mul_of_nonneg_left hW (sub_pos.mpr hl.2).le
  have hsta := Y.stationarity hp j m
  change (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit j m) =
    _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext j) m) +
      _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev j) m) -
      sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) at hsta
  rw [grad_pos p _ (hU j), grad_pos p _ (hB _), grad_pos p _ (hB _), grad_pos p _ hw] at hsta
  have hpower : A * Y.inputUnit j m ^ s ≤ A * d ^ s := by
    dsimp only [A, ell, s, W, d] at *
    nlinarith only [hsta, hsum, hweighted]
  have hpow : Y.inputUnit j m ^ s ≤ d ^ s := by
    apply (mul_le_mul_iff_right₀ hA).mp
    convert! hpower using 1 <;> ring
  exact (Real.rpow_le_rpow_iff (hU j).le hd.le hs).mp hpow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The least T input is strictly below the actual total, using the same own lengths. -/
private theorem SharpTriple.t_column_least_input_lt_total {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hT : Y.IsTColumn i m) :
    Y.inputUnit i m < stationarityTotal Y.inputs m := by
  let S := ∑ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)
  have hS : 1 < S := by
    simpa only [S, Fin.sum_univ_three, inputSizeSum] using Y.input_sum_gt_one
  have hu : 0 < Y.inputUnit i m := div_pos (hT.1 i) (Y.input_pos i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (Y.t_column_input_order hp i m hT j) (Y.input_pos j).le
  have htotal : (∑ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j) * Y.inputUnit j m) = stationarityTotal Y.inputs m := by
    have he (j : Fin 3) : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j) * Y.inputUnit j m = Y.inputs j m := by
      unfold SharpTriple.inputUnit
      rw [mul_div_cancel₀ _ (Y.input_pos j).ne']
    simp only [he, stationarityTotal, Finset.sum_apply]
  have hscaled : S * Y.inputUnit i m ≤ stationarityTotal Y.inputs m := by
    change (∑ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) * Y.inputUnit i m ≤ stationarityTotal Y.inputs m
    rw [Finset.sum_mul, ← htotal]
    exact hsum
  have hstrict := mul_pos (sub_pos.mpr hS) hu
  nlinarith only [hscaled, hstrict]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- All original T ratios have their exact closed domains and least-diagonal relations. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hT : Y.IsTColumn i m) (hhead : stationarityTotal Y.inputs m < Y.pairUnit i m) :
    let d := Y.pairUnit i m
    stationarityTotal Y.inputs m / d ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ j, Y.inputUnit j m / d ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ j, Y.inputUnit i m / d ≤ Y.inputUnit j m / d) ∧
      Y.inputUnit i m / d < stationarityTotal Y.inputs m / d := by
  have hd : 0 < Y.pairUnit i m := hw.trans hhead
  refine ⟨⟨div_pos hw hd, (div_lt_one hd).mpr hhead⟩, ?_, ?_, ?_⟩
  · intro j
    exact ⟨div_pos (div_pos (hT.1 j) (Y.input_pos j)) hd,
      (div_le_one hd).mpr (Y.t_column_inputs_le_head hp i m hw hT hhead j)⟩
  · intro j
    exact (div_le_div_iff_of_pos_right hd).mpr (Y.t_column_input_order hp i m hT j)
  · exact (div_lt_div_iff_of_pos_right hd).mpr (Y.t_column_least_input_lt_total hp i m hT)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

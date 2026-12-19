-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.d_column_angular_budget
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T01:11:48.345231+00:00
-- url     : https://prove2.me/submissions/ad4ae482-9feb-4176-bc3f-0cbe5197ff20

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
import Theorems.hex_4f.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_dominance
import Theorems.hex_0e.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_stationarity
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
private theorem grad_pos (p x : ℝ) (hx : 0 < x) : _root_.HlawkaSchatten.powerGradient p x = x ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem grad_neg (p x : ℝ) (hx : x < 0) : _root_.HlawkaSchatten.powerGradient p x = -|x| ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_neg hx, SignType.coe_neg, SignType.coe_one, neg_mul, one_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem angular_identity {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) :
    sharpReciprocal p * stationarityTotal Y.inputs m ^ (p - 1) +
      (2 - sharpReciprocal p) * (∑ j, |Y.inputUnit j m| ^ (p - 1)) =
      2 * Y.pairUnit i m ^ (p - 1) := by
  have hsta (j : Fin 3) :
      (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit j m) +
        sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) =
      (∑ r, _root_.HlawkaSchatten.powerGradient p (Y.pairUnit r m)) - _root_.HlawkaSchatten.powerGradient p (Y.pairUnit j m) := by
    have h := Y.stationarity hp j m
    change (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit j m) =
      _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext j) m) +
        _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev j) m) -
        sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) at h
    rw [sum_cyclic (fun r => _root_.HlawkaSchatten.powerGradient p (Y.pairUnit r m)) j]
    linear_combination h
  have hsgn (j : Fin 3) : _root_.HlawkaSchatten.powerGradient p (Y.inputUnit j m) =
      if j = i then -|Y.inputUnit j m| ^ (p - 1) else |Y.inputUnit j m| ^ (p - 1) := by
    by_cases hji : j = i
    · subst j
      rw [if_pos rfl]
      exact grad_neg p _ (div_neg_of_neg_of_pos hD.1 (Y.input_pos i))
    · have hjpos : 0 < Y.inputUnit j m := div_pos (hD.2 j hji) (Y.input_pos j)
      rw [if_neg hji, grad_pos p _ hjpos, abs_of_pos hjpos]
  have hfin01 : (0 : Fin 3) ≠ 1 := by decide
  have hfin02 : (0 : Fin 3) ≠ 2 := by decide
  have hfin10 : (1 : Fin 3) ≠ 0 := by decide
  have hfin12 : (1 : Fin 3) ≠ 2 := by decide
  have hfin20 : (2 : Fin 3) ≠ 0 := by decide
  have hfin21 : (2 : Fin 3) ≠ 1 := by decide
  have hfinTwo : (⟨2, by decide⟩ : Fin 3) = (2 : Fin 3) := rfl
  have hsignsum : (∑ j, _root_.HlawkaSchatten.powerGradient p (Y.inputUnit j m)) -
      2 * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit i m) = ∑ j, |Y.inputUnit j m| ^ (p - 1) := by
    fin_cases i <;> simp only [Fin.sum_univ_three, hsgn, hfinTwo] <;> norm_num [hfin01, hfin02, hfin10, hfin12, hfin20, hfin21, hfinTwo] <;> ring
  have hlin : (2 - sharpReciprocal p) *
        ((∑ j, _root_.HlawkaSchatten.powerGradient p (Y.inputUnit j m)) - 2 * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit i m)) +
      sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) =
      2 * _root_.HlawkaSchatten.powerGradient p (Y.pairUnit i m) := by
    have h0 := hsta 0
    have h1 := hsta 1
    have h2 := hsta 2
    have hi := hsta i
    simp only [Fin.sum_univ_three] at h0 h1 h2 hi ⊢
    nlinarith only [h0, h1, h2, hi]
  have hdom := Y.d_column_dominance hp i m hw hD
  rw [hsignsum, grad_pos p _ hw, grad_pos p _ hdom.1] at hlin
  linarith only [hlin]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Four actual nonnegative angular charges sum to two at the same negative column. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) :
    sharpReciprocal p * (stationarityTotal Y.inputs m / Y.pairUnit i m) ^ (p - 1) +
      (2 - sharpReciprocal p) * (∑ j, (|Y.inputUnit j m| / Y.pairUnit i m) ^ (p - 1)) = 2 := by
  have hdom := Y.d_column_dominance hp i m hw hD
  have hd : 0 < Y.pairUnit i m ^ (p - 1) := Real.rpow_pos_of_pos hdom.1 _
  rw [Real.div_rpow hw.le hdom.1.le]
  simp_rw [Real.div_rpow (abs_nonneg _) hdom.1.le]
  rw [← Finset.sum_div]
  have ha := angular_identity hp Y i m hw hD
  convert! congrArg (fun v : ℝ => v / Y.pairUnit i m ^ (p - 1)) ha using 1 <;> field_simp [hd.ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

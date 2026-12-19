-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.d_column_dominance
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T00:06:59.196315+00:00
-- url     : https://prove2.me/submissions/a2be91bb-cfbc-4949-ab42-12721ad31875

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
import Theorems.hex_e9.hex_d7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_pair_weight_bounds
import Theorems.hex_0e.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_stationarity
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_f6.hex_bd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_mul_of_pos
import Theorems.hex_65.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_neg
import Theorems.hex_80.hex_98.Thm_HlawkaDiagonal_v1_HlawkaSchatten_strictMono_signedPower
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
private theorem next_next (i : Fin 3) : projectionNext (projectionNext i) = projectionPrev i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem prev_prev (i : Fin 3) : projectionPrev (projectionPrev i) = projectionNext i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem next_prev (i : Fin 3) : projectionNext (projectionPrev i) = i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem prev_next (i : Fin 3) : projectionPrev (projectionNext i) = i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem next_ne (i : Fin 3) : projectionNext i ≠ i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem prev_ne (i : Fin 3) : projectionPrev i ≠ i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem index_cases (i j : Fin 3) :
    j = i ∨ j = projectionNext i ∨ j = projectionPrev i := by
  fin_cases i <;> fin_cases j <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem total_entries (X : Fin 3 → Fin 3 → ℝ) (i m : Fin 3) :
    stationarityTotal X m = X i m + X (projectionNext i) m + X (projectionPrev i) m := by
  fin_cases i <;>
    simp [stationarityTotal, Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_entries (X : Fin 3 → Fin 3 → ℝ) (i m : Fin 3) :
    stationarityPair X i m = X (projectionNext i) m + X (projectionPrev i) m := by
  change stationarityTotal X m - X i m = _
  rw [total_entries X i m]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_strictMono {p : ℝ} (hp : 1 < p) : StrictMono (_root_.HlawkaSchatten.powerGradient p) := by
  intro x y hxy
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower, _root_.HlawkaSchatten.powerGradient_eq_signedPower]
  exact strictMono_signedPower (sub_pos.mpr hp) hxy
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_nonneg (p : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ _root_.HlawkaSchatten.powerGradient p x :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) hx
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_nonpos (p : ℝ) {x : ℝ} (hx : x ≤ 0) :
    _root_.HlawkaSchatten.powerGradient p x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg x) _) hx
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_pos_abs (p x : ℝ) (hx : 0 < x) :
    _root_.HlawkaSchatten.powerGradient p x = |x| ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_pos hx, SignType.coe_one, one_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_neg_abs (p x : ℝ) (hx : x < 0) :
    _root_.HlawkaSchatten.powerGradient p x = -|x| ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_neg hx, SignType.coe_neg, SignType.coe_one, neg_mul, one_mul]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_pos_rpow (p x : ℝ) (hx : 0 < x) :
    _root_.HlawkaSchatten.powerGradient p x = x ^ (p - 1) := by
  rw [gradient_pos_abs p x hx, abs_of_pos hx]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_abs (p x : ℝ) : _root_.HlawkaSchatten.powerGradient p |x| = |_root_.HlawkaSchatten.powerGradient p x| := by
  simp only [_root_.HlawkaSchatten.powerGradient, abs_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) (p - 2))]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_div_pos (p x : ℝ) {c : ℝ} (hc : 0 < c) :
    _root_.HlawkaSchatten.powerGradient p (x / c) = (c ^ (p - 1))⁻¹ * _root_.HlawkaSchatten.powerGradient p x := by
  have hpow : 0 < c ^ (p - 1) := Real.rpow_pos_of_pos hc _
  have h := powerGradient_mul_of_pos p (x / c) hc
  rw [mul_div_cancel₀ _ hc.ne'] at h
  calc
    _root_.HlawkaSchatten.powerGradient p (x / c) = ((c ^ (p - 1))⁻¹ * c ^ (p - 1)) *
        _root_.HlawkaSchatten.powerGradient p (x / c) := by rw [inv_mul_cancel₀ hpow.ne', one_mul]
    _ = (c ^ (p - 1))⁻¹ * (c ^ (p - 1) * _root_.HlawkaSchatten.powerGradient p (x / c)) := by ring
    _ = (c ^ (p - 1))⁻¹ * _root_.HlawkaSchatten.powerGradient p x := by rw [← h]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem input_abs_scaled {p : ℝ} (Y : SharpTriple p) (A : ℝ) (i m : Fin 3) :
    A * |Y.inputUnit i m| ^ (p - 1) =
      A / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) ^ (p - 1) * |Y.inputs i m| ^ (p - 1) := by
  unfold SharpTriple.inputUnit
  rw [abs_div, abs_of_pos (Y.input_pos i),
    Real.div_rpow (abs_nonneg _) (Y.input_pos i).le (p - 1)]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem coefficient_stationarity {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) :
    (2 - sharpReciprocal p) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) ^ (p - 1) *
        _root_.HlawkaSchatten.powerGradient p (Y.inputs i m) +
      sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) =
        _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext i) m) +
          _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev i) m) := by
  have h := Y.stationarity hp i m
  rw [gradient_div_pos p _ (Y.input_pos i)] at h
  change (2 - sharpReciprocal p) *
      ((_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) ^ (p - 1))⁻¹ * _root_.HlawkaSchatten.powerGradient p (Y.inputs i m)) =
    _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext i) m) +
      _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev i) m) -
        sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) at h
  simp only [div_eq_mul_inv]
  linear_combination h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem weighted_gradient_upper {p a b u v : ℝ} (hp : 1 < p)
    (hb : 0 < b) (hba : b ≤ a) (huv : u < v) (hv : 0 ≤ v) :
    b * _root_.HlawkaSchatten.powerGradient p u < a * _root_.HlawkaSchatten.powerGradient p v :=
  (mul_lt_mul_of_pos_left (gradient_strictMono hp huv) hb).trans_le
    (mul_le_mul_of_nonneg_right hba (gradient_nonneg p hv))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem weighted_gradient_lower {p a b u v : ℝ} (hp : 1 < p)
    (hb : 0 < b) (hba : b ≤ a) (huv : u < v) (hu : u ≤ 0) :
    a * _root_.HlawkaSchatten.powerGradient p u < b * _root_.HlawkaSchatten.powerGradient p v :=
  (mul_le_mul_of_nonpos_right hba (gradient_nonpos p hu)).trans_lt
    (mul_lt_mul_of_pos_left (gradient_strictMono hp huv) hb)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem d_algebra (Q0 Q1 Q2 W F0 F1 F2 : ℝ)
    (he0 : -Q0 = F1 + F2 - W) (he1 : Q1 = F2 + F0 - W) (he2 : Q2 = F0 + F1 - W)
    (h1l : -Q0 < F1) (h2l : -Q0 < F2) (h1u : F1 < Q2) (_h2u : F2 < Q1)
    (hown : -Q1 < F1 ∨ -Q2 < F2) :
    W < F0 ∧ Q0 < F0 ∧ Q1 < F0 ∧ Q2 < F0 ∧ |F1| < F0 ∧ |F2| < F0 := by
  have h0 : Q0 < F0 := by rcases hown with h | h <;> linarith
  have h1 : Q1 < F0 := by linarith
  have h2 : Q2 < F0 := by linarith
  refine ⟨by linarith, h0, h1, h2, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> linarith
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- In a D column the assigned pair dominates every input and both other signed pairs. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (i m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hD : Y.IsDColumn i m) :
    0 < Y.pairUnit i m ∧
      sharpReciprocal p * (stationarityTotal Y.inputs m) ^ (p - 1) <
        Y.pairUnit i m ^ (p - 1) ∧
      (∀ j : Fin 3, (2 - sharpReciprocal p) * |Y.inputUnit j m| ^ (p - 1) <
        Y.pairUnit i m ^ (p - 1)) ∧
      ∀ j : Fin 3, j ≠ i → |Y.pairUnit j m| < Y.pairUnit i m := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent.trans hp]
  let x := Y.inputs i m
  let y := Y.inputs (projectionNext i) m
  let z := Y.inputs (projectionPrev i) m
  let w := stationarityTotal Y.inputs m
  let A := 2 - sharpReciprocal p
  let Ai := A / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs i) ^ (p - 1)
  let Aj := A / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionNext i)) ^ (p - 1)
  let Ak := A / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs (projectionPrev i)) ^ (p - 1)
  let BN := (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionNext i)) ^ (p - 1))⁻¹
  let BP := (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs (projectionPrev i)) ^ (p - 1))⁻¹
  let Q0 := Ai * |x| ^ (p - 1)
  let Q1 := Aj * |y| ^ (p - 1)
  let Q2 := Ak * |z| ^ (p - 1)
  let W := sharpReciprocal p * w ^ (p - 1)
  let F0 := _root_.HlawkaSchatten.powerGradient p (Y.pairUnit i m)
  let F1 := _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext i) m)
  let F2 := _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev i) m)
  have hx : x < 0 := hD.1
  have hy : 0 < y := hD.2 _ (next_ne i)
  have hz : 0 < z := hD.2 _ (prev_ne i)
  have hsum : w = x + y + z := total_entries Y.inputs i m
  have hBN : 0 < BN := inv_pos.mpr (Real.rpow_pos_of_pos (Y.pair_pos _) _)
  have hBP : 0 < BP := inv_pos.mpr (Real.rpow_pos_of_pos (Y.pair_pos _) _)
  have hBNi : BN ≤ Ai := (Y.pair_weight_bounds hp i).1
  have hBPi : BP ≤ Ai := (Y.pair_weight_bounds hp i).2
  have hBNk : BN ≤ Ak := by
    have h := (Y.pair_weight_bounds hp (projectionPrev i)).2
    simpa only [prev_prev] using h
  have hBPj : BP ≤ Aj := by
    have h := (Y.pair_weight_bounds hp (projectionNext i)).1
    simpa only [next_next] using h
  have hPN : stationarityPair Y.inputs (projectionNext i) m = x + z := by
    rw [pair_entries, next_next, prev_next]
    dsimp only [x, z]
    ring
  have hPP : stationarityPair Y.inputs (projectionPrev i) m = x + y := by
    dsimp only [x, y]
    rw [pair_entries, next_prev, prev_prev]
  have hF1 : F1 = BN * _root_.HlawkaSchatten.powerGradient p (x + z) := by
    dsimp only [F1, SharpTriple.pairUnit]
    rw [gradient_div_pos p _ (Y.pair_pos (projectionNext i)), hPN]
  have hF2 : F2 = BP * _root_.HlawkaSchatten.powerGradient p (x + y) := by
    dsimp only [F2, SharpTriple.pairUnit]
    rw [gradient_div_pos p _ (Y.pair_pos (projectionPrev i)), hPP]
  have h1l : -Q0 < F1 := by
    rw [hF1]
    have h := weighted_gradient_lower hp1 hBN hBNi (by linarith : x < x + z) hx.le
    rw [gradient_neg_abs p x hx] at h
    dsimp only [Q0]
    nlinarith only [h]
  have h2l : -Q0 < F2 := by
    rw [hF2]
    have h := weighted_gradient_lower hp1 hBP hBPi (by linarith : x < x + y) hx.le
    rw [gradient_neg_abs p x hx] at h
    dsimp only [Q0]
    nlinarith only [h]
  have h1u : F1 < Q2 := by
    rw [hF1]
    have h := weighted_gradient_upper hp1 hBN hBNk (by linarith : x + z < z) hz.le
    rw [gradient_pos_abs p z hz] at h
    exact h
  have h2u : F2 < Q1 := by
    rw [hF2]
    have h := weighted_gradient_upper hp1 hBP hBPj (by linarith : x + y < y) hy.le
    rw [gradient_pos_abs p y hy] at h
    exact h
  have hown : -Q1 < F1 ∨ -Q2 < F2 := by
    rcases le_total Ak Aj with hkj | hjk
    · left
      rw [hF1]
      have h := weighted_gradient_lower hp1 hBN (hBNk.trans hkj)
        (by linarith [hw] : -y < x + z) (by linarith : -y ≤ 0)
      rw [powerGradient_neg, gradient_pos_abs p y hy] at h
      dsimp only [Q1]
      nlinarith only [h]
    · right
      rw [hF2]
      have h := weighted_gradient_lower hp1 hBP (hBPj.trans hjk)
        (by linarith [hw] : -z < x + y) (by linarith : -z ≤ 0)
      rw [powerGradient_neg, gradient_pos_abs p z hz] at h
      dsimp only [Q2]
      nlinarith only [h]
  have e0 := coefficient_stationarity hp Y i m
  change Ai * _root_.HlawkaSchatten.powerGradient p x + sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p w = F1 + F2 at e0
  rw [gradient_neg_abs p x hx, gradient_pos_rpow p w hw] at e0
  have he0 : -Q0 = F1 + F2 - W := by
    dsimp only [Q0, W]
    nlinarith only [e0]
  have e1 := coefficient_stationarity hp Y (projectionNext i) m
  simp only [next_next, prev_next] at e1
  change Aj * _root_.HlawkaSchatten.powerGradient p y + sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p w = F2 + F0 at e1
  rw [gradient_pos_abs p y hy, gradient_pos_rpow p w hw] at e1
  have he1 : Q1 = F2 + F0 - W := by
    dsimp only [Q1, W]
    linarith only [e1]
  have e2 := coefficient_stationarity hp Y (projectionPrev i) m
  simp only [next_prev, prev_prev] at e2
  change Ak * _root_.HlawkaSchatten.powerGradient p z + sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p w = F0 + F1 at e2
  rw [gradient_pos_abs p z hz, gradient_pos_rpow p w hw] at e2
  have he2 : Q2 = F0 + F1 - W := by
    dsimp only [Q2, W]
    linarith only [e2]
  have hdom := d_algebra Q0 Q1 Q2 W F0 F1 F2 he0 he1 he2 h1l h2l h1u h2u hown
  have hhead : 0 < Y.pairUnit i m := by
    unfold SharpTriple.pairUnit
    apply div_pos _ (Y.pair_pos i)
    rw [pair_entries]
    exact add_pos hy hz
  have hF0 : F0 = Y.pairUnit i m ^ (p - 1) := gradient_pos_rpow p _ hhead
  refine ⟨hhead, ?_, ?_, ?_⟩
  · rw [← hF0]
    exact hdom.1
  · intro j
    rw [input_abs_scaled, ← hF0]
    rcases index_cases i j with hji | hjn | hjp
    · subst j
      exact hdom.2.1
    · subst j
      exact hdom.2.2.1
    · subst j
      exact hdom.2.2.2.1
  · intro j hji
    rcases index_cases i j with h | h | h
    · exact (hji h).elim
    · subst j
      apply (gradient_strictMono hp1).lt_iff_lt.mp
      rw [gradient_abs]
      exact hdom.2.2.2.2.1
    · subst j
      apply (gradient_strictMono hp1).lt_iff_lt.mp
      rw [gradient_abs]
      exact hdom.2.2.2.2.2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

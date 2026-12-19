-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.column_labels_bijective_and_t_head
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T02:22:29.386739+00:00
-- url     : https://prove2.me/submissions/39cbf69d-14c9-4360-87d0-16ee2a8bbe3f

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
import Theorems.hex_5b.hex_7e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_two_row_strict
import Theorems.hex_0e.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_stationarity
import Theorems.hex_d7.hex_ee.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_nonlabel_pair_lt_total
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_cd.hex_87.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_add
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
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
private theorem next_ne (i : Fin 3) : projectionNext i ≠ i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem next_prev_ne (i : Fin 3) : projectionNext i ≠ projectionPrev i := by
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
private theorem sum_cyclic (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ r, f r = f i + f (projectionNext i) + f (projectionPrev i) := by
  fin_cases i <;> simp [Fin.sum_univ_three, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem gradient_pos (p x : ℝ) (hx : 0 < x) :
    _root_.HlawkaSchatten.powerGradient p x = x ^ (p - 1) := by
  rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower]
  simp only [_root_.HlawkaSchatten.signedPower, sign_pos hx, SignType.coe_one, one_mul, abs_of_pos hx]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem conjugate_product {p : ℝ} (hp : 1 < p) :
    (p - 1) * (p / (p - 1)) = p := by
  field_simp [(sub_pos.mpr hp).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem charged_power {p A : ℝ} (hp : 1 < p) (hA : 0 ≤ A) (x : ℝ) :
    |A * |x| ^ (p - 1)| ^ (p / (p - 1)) =
      A ^ (p / (p - 1)) * |x| ^ p := by
  rw [abs_mul, abs_of_nonneg hA,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
    Real.mul_rpow hA (Real.rpow_nonneg (abs_nonneg x) _),
    ← Real.rpow_mul (abs_nonneg x), conjugate_product hp]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem normalized_power_sum {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) : ∑ m : Fin 3, |v m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v| ^ p = 1 := by
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m| ^ p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem input_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) (i : Fin 3) :
    ∑ m : Fin 3, |Y.inputUnit i m| ^ p = 1 :=
  normalized_power_sum hp _ (Y.input_pos i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) (i : Fin 3) :
    ∑ m : Fin 3, |Y.pairUnit i m| ^ p = 1 :=
  normalized_power_sum hp _ (Y.pair_pos i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem total_power_sum {p : ℝ} (hp : 0 < p) (Y : SharpTriple p) :
    ∑ m : Fin 3, |stationarityTotal Y.inputs m| ^ p = 1 := by
  have h := lpNorm_rpow hp (stationarityTotal Y.inputs)
  rw [Y.total_one, Real.one_rpow] at h
  simpa only [Real.norm_eq_abs] using h.symm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem dual_norm_contradiction {q A δ : ℝ} (hq : 1 < q)
    (hδ : 0 ≤ δ) (hA : A = 1 + δ) (Q G E : Fin 3 × Fin 2 → ℝ)
    (hQ : (∑ r, |Q r| ^ q) = 2 * A ^ q)
    (hG : (∑ r, |G r| ^ q) = 2)
    (hE : (∑ r, |E r| ^ q) ≤ 2 * δ ^ q)
    (hstrict : (∑ r, |Q r| ^ q) < ∑ r, |(G + E) r| ^ q) : False := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hA0 : 0 ≤ A := by linarith
  have hQpow : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm q Q ^ q = 2 * A ^ q := by
    simpa only [lpNorm_rpow hq0, Real.norm_eq_abs] using hQ
  have hGpow : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm q G ^ q = 2 := by
    simpa only [lpNorm_rpow hq0, Real.norm_eq_abs] using hG
  have hEpow : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm q E ^ q ≤ 2 * δ ^ q := by
    simpa only [lpNorm_rpow hq0, Real.norm_eq_abs] using hE
  have hQnorm : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm q Q = A * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm q G := by
    apply (Real.rpow_left_inj (lpNorm_nonneg q Q)
      (mul_nonneg hA0 (lpNorm_nonneg q G)) hq0.ne').mp
    rw [hQpow, Real.mul_rpow hA0 (lpNorm_nonneg q G), hGpow]
    ring
  have hEnorm : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm q E ≤ δ * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm q G := by
    apply (Real.rpow_le_rpow_iff (lpNorm_nonneg q E)
      (mul_nonneg hδ (lpNorm_nonneg q G)) hq0).mp
    rw [Real.mul_rpow hδ (lpNorm_nonneg q G), hGpow]
    nlinarith only [hEpow]
  have hlt : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm q Q < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm q (G + E) := by
    apply (Real.rpow_lt_rpow_iff (lpNorm_nonneg q Q)
      (lpNorm_nonneg q (G + E)) hq0).mp
    simpa only [lpNorm_rpow hq0, Real.norm_eq_abs] using hstrict
  have htri := lpNorm_add hq.le G E
  rw [hQnorm, hA] at hlt
  nlinarith only [hEnorm, hlt, htri]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem two_row_stationarity {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (k m : Fin 3) :
    (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit (projectionNext k) m) =
        _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionPrev k) m) +
          _root_.HlawkaSchatten.powerGradient p (Y.pairUnit k m) -
            sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) ∧
      (2 - sharpReciprocal p) * _root_.HlawkaSchatten.powerGradient p (Y.inputUnit (projectionPrev k) m) =
        _root_.HlawkaSchatten.powerGradient p (Y.pairUnit (projectionNext k) m) +
          _root_.HlawkaSchatten.powerGradient p (Y.pairUnit k m) -
            sharpReciprocal p * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) := by
  constructor
  · have h := Y.stationarity hp (projectionNext k) m
    fin_cases k <;>
      simp [SharpTriple.inputUnit, SharpTriple.pairUnit, projectionNext, projectionPrev] at h ⊢ <;>
        linarith only [h]
  · have h := Y.stationarity hp (projectionPrev k) m
    fin_cases k <;>
      simp [SharpTriple.inputUnit, SharpTriple.pairUnit, projectionNext, projectionPrev] at h ⊢ <;>
        linarith only [h]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem positive_pair_entry {p : ℝ} (Y : SharpTriple p) (m : Fin 3)
    (hpos : ∀ r : Fin 3, 0 < Y.inputs r m) (r : Fin 3) :
    0 < Y.pairUnit r m := by
  have he : stationarityPair Y.inputs r m =
      Y.inputs (projectionNext r) m + Y.inputs (projectionPrev r) m := by
    change stationarityTotal Y.inputs m - Y.inputs r m = _
    have ht : stationarityTotal Y.inputs m = ∑ a, Y.inputs a m := by
      simp only [stationarityTotal, Finset.sum_apply]
    rw [ht, sum_cyclic (fun a => Y.inputs a m) r]
    ring
  apply div_pos _ (Y.pair_pos r)
  rw [he]
  exact add_pos (hpos _) (hpos _)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem t_row_bounds {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (k m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hpos : ∀ r : Fin 3, 0 < Y.inputs r m)
    (hBk : Y.pairUnit k m ≤ stationarityTotal Y.inputs m) :
    (2 - sharpReciprocal p) * |Y.inputUnit (projectionNext k) m| ^ (p - 1) ≤
        |Y.pairUnit (projectionPrev k) m| ^ (p - 1) +
          (1 - sharpReciprocal p) * (stationarityTotal Y.inputs m) ^ (p - 1) ∧
      (2 - sharpReciprocal p) * |Y.inputUnit (projectionPrev k) m| ^ (p - 1) ≤
        |Y.pairUnit (projectionNext k) m| ^ (p - 1) +
          (1 - sharpReciprocal p) * (stationarityTotal Y.inputs m) ^ (p - 1) := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent.trans hp]
  have hG : _root_.HlawkaSchatten.powerGradient p (Y.pairUnit k m) ≤
      _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) := by
    rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower, _root_.HlawkaSchatten.powerGradient_eq_signedPower]
    exact (strictMono_signedPower (sub_pos.mpr hp1)).monotone hBk
  have hs := two_row_stationarity hp Y k m
  have hUn : 0 < Y.inputUnit (projectionNext k) m :=
    div_pos (hpos _) (Y.input_pos _)
  have hUp : 0 < Y.inputUnit (projectionPrev k) m :=
    div_pos (hpos _) (Y.input_pos _)
  have hBn := positive_pair_entry Y m hpos (projectionNext k)
  have hBp := positive_pair_entry Y m hpos (projectionPrev k)
  simp only [gradient_pos p _ hUn, gradient_pos p _ hUp, gradient_pos p _ hBn,
    gradient_pos p _ hBp, gradient_pos p _ hw] at hs
  rw [gradient_pos p _ hw] at hG
  simp only [abs_of_pos hUn, abs_of_pos hUp, abs_of_pos hBn, abs_of_pos hBp]
  constructor <;> nlinarith only [hs.1, hs.2, hG]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem t_row_strict {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (k m : Fin 3) (hw : 0 < stationarityTotal Y.inputs m)
    (hpos : ∀ r : Fin 3, 0 < Y.inputs r m)
    (hBk : Y.pairUnit k m < stationarityTotal Y.inputs m) :
    (2 - sharpReciprocal p) * |Y.inputUnit (projectionNext k) m| ^ (p - 1) <
        |Y.pairUnit (projectionPrev k) m| ^ (p - 1) +
          (1 - sharpReciprocal p) * (stationarityTotal Y.inputs m) ^ (p - 1) ∧
      (2 - sharpReciprocal p) * |Y.inputUnit (projectionPrev k) m| ^ (p - 1) <
        |Y.pairUnit (projectionNext k) m| ^ (p - 1) +
          (1 - sharpReciprocal p) * (stationarityTotal Y.inputs m) ^ (p - 1) := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent.trans hp]
  have hG : _root_.HlawkaSchatten.powerGradient p (Y.pairUnit k m) <
      _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y.inputs m) := by
    rw [_root_.HlawkaSchatten.powerGradient_eq_signedPower, _root_.HlawkaSchatten.powerGradient_eq_signedPower]
    exact strictMono_signedPower (sub_pos.mpr hp1) hBk
  have hs := two_row_stationarity hp Y k m
  have hUn : 0 < Y.inputUnit (projectionNext k) m :=
    div_pos (hpos _) (Y.input_pos _)
  have hUp : 0 < Y.inputUnit (projectionPrev k) m :=
    div_pos (hpos _) (Y.input_pos _)
  have hBn := positive_pair_entry Y m hpos (projectionNext k)
  have hBp := positive_pair_entry Y m hpos (projectionPrev k)
  simp only [gradient_pos p _ hUn, gradient_pos p _ hUp, gradient_pos p _ hBn,
    gradient_pos p _ hBp, gradient_pos p _ hw] at hs
  rw [gradient_pos p _ hw] at hG
  simp only [abs_of_pos hUn, abs_of_pos hUp, abs_of_pos hBn, abs_of_pos hBp]
  constructor <;> nlinarith only [hs.1, hs.2, hG]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem two_power_le {q a b c d e : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha' : a ≤ d + e) (hb' : b ≤ c + e) :
    |a| ^ q + |b| ^ q ≤ |d + e| ^ q + |c + e| ^ q := by
  rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg hd he),
    abs_of_nonneg (add_nonneg hc he)]
  exact add_le_add (Real.rpow_le_rpow ha ha' hq) (Real.rpow_le_rpow hb hb' hq)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem two_power_lt {q a b c d e : ℝ} (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha' : a < d + e) (hb' : b < c + e) :
    |a| ^ q + |b| ^ q < |d + e| ^ q + |c + e| ^ q := by
  rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg hd he),
    abs_of_nonneg (add_nonneg hc he)]
  exact add_lt_add (Real.rpow_lt_rpow ha ha' hq) (Real.rpow_lt_rpow hb hb' hq)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem actual_dual_contradiction {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m)
    (label : Fin 3 → Fin 3) (hlabel : ∀ m : Fin 3, Y.HasColumnLabel (label m) m)
    (k : Fin 3) (hDk : ∀ m, Y.IsDColumn (label m) m → label m ≠ k)
    (hTk : ∀ m, Y.IsTColumn (label m) m → Y.pairUnit k m ≤ stationarityTotal Y.inputs m)
    (hocc : ∃ m, label m ≠ k) : False := by
  classical
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent.trans hp]
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let q := p / (p - 1)
  let A := 2 - sharpReciprocal p
  let δ := 1 - sharpReciprocal p
  have hq : 1 < q := (lt_div_iff₀ (sub_pos.mpr hp1)).mpr (by linarith)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hδ : 0 < δ := sub_pos.mpr (sharpReciprocal_pos_and_lt_one hp).2
  have hA : 0 < A := by dsimp only [A]; linarith [(sharpReciprocal_pos_and_lt_one hp).2]
  let Q : Fin 3 × Fin 2 → ℝ := fun r =>
    if r.2 = 0 then A * |Y.inputUnit (projectionNext k) r.1| ^ (p - 1)
      else A * |Y.inputUnit (projectionPrev k) r.1| ^ (p - 1)
  let G : Fin 3 × Fin 2 → ℝ := fun r =>
    if Y.IsTColumn (label r.1) r.1 then
      if r.2 = 0 then |Y.pairUnit (projectionPrev k) r.1| ^ (p - 1)
        else |Y.pairUnit (projectionNext k) r.1| ^ (p - 1)
    else if r.2 = 0 then |Y.pairUnit (projectionNext k) r.1| ^ (p - 1)
      else |Y.pairUnit (projectionPrev k) r.1| ^ (p - 1)
  let E : Fin 3 × Fin 2 → ℝ := fun r =>
    if Y.IsTColumn (label r.1) r.1 then
      δ * (stationarityTotal Y.inputs r.1) ^ (p - 1) else 0
  have hcol (m : Fin 3) :
      (∑ r : Fin 2, |Q (m, r)| ^ q) ≤ ∑ r : Fin 2, |(G + E) (m, r)| ^ q := by
    rcases hlabel m with hD | hT
    · have hnt : ¬Y.IsTColumn (label m) m := by
        intro ht
        linarith [hD.1, ht.1 (label m)]
      have hneq := hDk m hD
      have hd : A ^ q * (|Y.inputUnit (projectionNext k) m| ^ p +
          |Y.inputUnit (projectionPrev k) m| ^ p) <
          |Y.pairUnit (projectionNext k) m| ^ p + |Y.pairUnit (projectionPrev k) m| ^ p := by
        rcases index_cases k (label m) with he | he | he
        · exact (hneq he).elim
        · rw [he] at hD
          exact Y.d_column_two_row_strict hp _ _ m (hw m) hD (next_prev_ne k).symm
        · rw [he] at hD
          have h := Y.d_column_two_row_strict hp _ _ m (hw m) hD (next_prev_ne k)
          simpa only [add_comm] using h
      simp only [Fin.sum_univ_two, Q, G, E, Pi.add_apply, hnt, ite_false, ite_true,
        one_ne_zero, add_zero]
      rw [charged_power hp1 hA.le, charged_power hp1 hA.le,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        conjugate_product hp1]
      nlinarith only [hd]
    · have hr := t_row_bounds hp Y k m (hw m) hT.1 (hTk m hT)
      have h := two_power_le hq0.le
        (mul_nonneg hA.le (Real.rpow_nonneg (abs_nonneg _) _))
        (mul_nonneg hA.le (Real.rpow_nonneg (abs_nonneg _) _))
        (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg hδ.le (Real.rpow_nonneg (hw m).le _)) hr.1 hr.2
      simpa only [Fin.sum_univ_two, Q, G, E, Pi.add_apply, hT, ite_true, ite_false,
        one_ne_zero] using h
  have hstrictcol (m : Fin 3) (hm : label m ≠ k) :
      (∑ r : Fin 2, |Q (m, r)| ^ q) < ∑ r : Fin 2, |(G + E) (m, r)| ^ q := by
    rcases hlabel m with hD | hT
    · have hnt : ¬Y.IsTColumn (label m) m := by
        intro ht
        linarith [hD.1, ht.1 (label m)]
      have hd : A ^ q * (|Y.inputUnit (projectionNext k) m| ^ p +
          |Y.inputUnit (projectionPrev k) m| ^ p) <
          |Y.pairUnit (projectionNext k) m| ^ p + |Y.pairUnit (projectionPrev k) m| ^ p := by
        rcases index_cases k (label m) with he | he | he
        · exact (hm he).elim
        · rw [he] at hD
          exact Y.d_column_two_row_strict hp _ _ m (hw m) hD (next_prev_ne k).symm
        · rw [he] at hD
          have h := Y.d_column_two_row_strict hp _ _ m (hw m) hD (next_prev_ne k)
          simpa only [add_comm] using h
      simp only [Fin.sum_univ_two, Q, G, E, Pi.add_apply, hnt, ite_false, ite_true,
        one_ne_zero, add_zero]
      rw [charged_power hp1 hA.le, charged_power hp1 hA.le,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        conjugate_product hp1]
      nlinarith only [hd]
    · have hk : Y.pairUnit k m < stationarityTotal Y.inputs m :=
        Y.t_column_nonlabel_pair_lt_total hp (label m) k m (hw m) hT (Ne.symm hm)
      have hr := t_row_strict hp Y k m (hw m) hT.1 hk
      have h := two_power_lt hq0
        (mul_nonneg hA.le (Real.rpow_nonneg (abs_nonneg _) _))
        (mul_nonneg hA.le (Real.rpow_nonneg (abs_nonneg _) _))
        (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg hδ.le (Real.rpow_nonneg (hw m).le _)) hr.1 hr.2
      simpa only [Fin.sum_univ_two, Q, G, E, Pi.add_apply, hT, ite_true, ite_false,
        one_ne_zero] using h
  have hQ : (∑ r, |Q r| ^ q) = 2 * A ^ q := by
    dsimp only [q]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Q, ite_true, ite_false,
      one_ne_zero, charged_power hp1 hA.le, Finset.sum_add_distrib,
      ← Finset.mul_sum, input_power_sum hp0 Y, mul_one]
    ring
  have hG : (∑ r, |G r| ^ q) = 2 := by
    rw [Fintype.sum_prod_type]
    have he (m : Fin 3) : (∑ r : Fin 2, |G (m, r)| ^ q) =
        |Y.pairUnit (projectionNext k) m| ^ p + |Y.pairUnit (projectionPrev k) m| ^ p := by
      dsimp only [q]
      by_cases ht : Y.IsTColumn (label m) m <;>
        simp only [Fin.sum_univ_two, G, ht, ite_true, ite_false, one_ne_zero,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), conjugate_product hp1] <;> ring
    simp only [he, Finset.sum_add_distrib, pair_power_sum hp0 Y]
    norm_num
  have hE : (∑ r, |E r| ^ q) ≤ 2 * δ ^ q := by
    rw [Fintype.sum_prod_type]
    have he (m : Fin 3) : (∑ r : Fin 2, |E (m, r)| ^ q) ≤
        2 * δ ^ q * |stationarityTotal Y.inputs m| ^ p := by
      by_cases ht : Y.IsTColumn (label m) m
      · simp only [Fin.sum_univ_two, E, ht, ite_true]
        rw [abs_mul, abs_of_pos hδ, abs_of_nonneg (Real.rpow_nonneg (hw m).le _),
          Real.mul_rpow hδ.le (Real.rpow_nonneg (hw m).le _),
          ← Real.rpow_mul (hw m).le, conjugate_product hp1, abs_of_pos (hw m)]
        ring_nf
        exact le_rfl
      · simp only [Fin.sum_univ_two, E, ht, ite_false, abs_zero, Real.zero_rpow hq0.ne',
          zero_add]
        positivity
    calc
      _ ≤ ∑ m : Fin 3, 2 * δ ^ q * |stationarityTotal Y.inputs m| ^ p :=
        Finset.sum_le_sum fun m _ => he m
      _ = _ := by rw [← Finset.mul_sum, total_power_sum hp0 Y, mul_one]
  have hstrict : (∑ r, |Q r| ^ q) < ∑ r, |(G + E) r| ^ q := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_lt_sum (fun m _ => hcol m)
    obtain ⟨m, hm⟩ := hocc
    exact ⟨m, Finset.mem_univ m, hstrictcol m hm⟩
  exact dual_norm_contradiction hq hδ.le (by dsimp only [A, δ]; ring) Q G E hQ hG hE hstrict
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Every label occurs, for any accepted choice of a maximal T label. -/
private theorem SharpTriple.column_labels_surjective {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m)
    (label : Fin 3 → Fin 3) (hlabel : ∀ m : Fin 3, Y.HasColumnLabel (label m) m) :
    Function.Surjective label := by
  classical
  by_contra hn
  have hmissing : ∃ k : Fin 3, ∀ m : Fin 3, label m ≠ k := by
    simpa only [Function.Surjective, not_forall, not_exists] using hn
  obtain ⟨k, hk⟩ := hmissing
  apply actual_dual_contradiction hp Y hw label hlabel k (fun m _ => hk m) _ ⟨0, hk 0⟩
  intro m hT
  exact (Y.t_column_nonlabel_pair_lt_total hp (label m) k m (hw m) hT (Ne.symm (hk m))).le
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The selected labels are bijective, and a selected T head exceeds the actual total. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ m : Fin 3, 0 < stationarityTotal Y.inputs m)
    (label : Fin 3 → Fin 3) (hlabel : ∀ m : Fin 3, Y.HasColumnLabel (label m) m) :
    Function.Bijective label ∧
      ∀ m : Fin 3, Y.IsTColumn (label m) m →
        stationarityTotal Y.inputs m < Y.pairUnit (label m) m := by
  classical
  have hs := Y.column_labels_surjective hp hw label hlabel
  have hb : Function.Bijective label := ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨hb, ?_⟩
  intro m0 hT0
  by_contra hn
  have hlow : Y.pairUnit (label m0) m0 ≤ stationarityTotal Y.inputs m0 := le_of_not_gt hn
  apply actual_dual_contradiction hp Y hw label hlabel (label m0) _ _ _
  · intro m hD he
    have hme : m = m0 := hb.1 he
    subst m
    linarith [hD.1, hT0.1 (label m0)]
  · intro m hT
    by_cases he : label m = label m0
    · have hme : m = m0 := hb.1 he
      subst m
      exact hlow
    · exact (Y.t_column_nonlabel_pair_lt_total hp (label m) (label m0) m (hw m)
        hT (Ne.symm he)).le
  · refine ⟨projectionNext m0, ?_⟩
    intro he
    exact next_ne m0 (hb.1 he)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

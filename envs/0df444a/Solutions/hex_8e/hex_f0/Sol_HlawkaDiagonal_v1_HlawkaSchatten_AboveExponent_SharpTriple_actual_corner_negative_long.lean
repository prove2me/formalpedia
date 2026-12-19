-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.actual_corner_negative_long
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:14:08.165976+00:00
-- url     : https://prove2.me/submissions/fb89228c-6bc3-47d2-b6d3-735f18bc94f3

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_55.hex_13.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ActualShortCorner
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
import Theorems.hex_15.hex_df.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_actual_corner_row_deficit
import Theorems.hex_31.hex_98.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_actual_short_corner_bootstrap
import Theorems.hex_34.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_angular
import Theorems.hex_df.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_domains
import Theorems.hex_fa.hex_67.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_lengths
import Theorems.hex_6f.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_negative_angular_lower
import Theorems.hex_e6.hex_78.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_corner_row_lower_power
import Theorems.hex_1f.hex_41.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mixed_corner_error_fraction_lt_length
import Theorems.hex_57.hex_38.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_low_charge_ratio
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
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
/-- The actual long D column pays the original corner inequality(4), with no row or pair oracle. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (hp3 : p ≤ 3) (Y : SharpTriple p) (isT : Bool)
    (hw : ∀ i : Fin 3, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1)
    (hkind : if isT then Y.IsTColumn 2 2 else Y.IsDColumn 2 2)
    (hhead : isT = true → stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (hR : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2) ≤ (4 / 25 : ℝ)) :
    let s := p - 1
    let k := sharpReciprocal p / (2 - sharpReciprocal p)
    let R := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2)
    let E := Y.shortCornerSize isT ^ p
    let W := E / (1 - E)
    1 + (1 - W) ^ (s / p) * (1 + k * (2 : ℝ) ^ (1 - s) * R ^ s) ≤ 1 + k := by
  let s := p - 1
  let k := sharpReciprocal p / (2 - sharpReciprocal p)
  let a := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0)
  let b := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1)
  let m := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 2)
  let R := b + m
  let Q := Y.shortCornerSize isT
  let E := Q ^ p
  let W := E / (1 - E)
  let V := Y.columnTotalRatio 0 0
  let t := Y.columnAbsRatio 0 0 0
  let y := Y.columnAbsRatio 0 0 1
  let l := Y.columnAbsRatio 0 0 2
  let P := _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y.inputs 0)
  let c := (283 / 200 : ℝ) * s
  have hs : 1 < s := by dsimp only [s]; linarith only [two_lt_criticalExponent, hp]
  have hs2 : s ≤ 2 := by dsimp only [s]; linarith only [hp3]
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsp : s ≤ p := by dsimp only [s]; linarith
  have hRpos : 0 < R := add_pos (Y.input_pos 1) (Y.input_pos 2)
  have hc : c ∈ Set.Icc (0 : ℝ) (283 / 100) := by dsimp only [c]; constructor <;> nlinarith only [hs0, hs2]
  obtain ⟨ha92, hQ, hQhalf, hlen, hang, hupper, hER⟩ :=
    Y.actual_short_corner_bootstrap hp hp3 isT (hw 1) (hw 2) hD1 hkind hhead hR
  have hupper' : E ≤ (c * R / (23 / 25 : ℝ)) ^ ((s + 1) / (s - 1)) := by
    convert! hupper using 1 <;> congr 1 <;> dsimp only [s, c, R, b, m] <;> ring
  have hW := mixed_corner_error_fraction_lt_length hs hs2 ⟨hRpos, hR⟩ hc
    (Real.rpow_nonneg hQ p) hupper'
  have hW' : W ∈ Set.Icc (0 : ℝ) 1 := ⟨hW.1, by linarith only [hW.2, hR]⟩
  have h0 := Y.column_head_domains hp 0 0 false (hw 0) hD0 (by simp)
  have hy : y ∈ Set.Icc (0 : ℝ) 1 := h0.2.2.1 1
  have hl : l ∈ Set.Icc (0 : ℝ) 1 := h0.2.2.1 2
  have hdef := Y.actual_corner_row_deficit hp hp3 false isT hw hD0 (by simp) hD1 hkind hhead hR
  have hpowers := corner_row_lower_power hp0 hs0 hsp hy hl hW' hdef
  have hlength := Y.column_head_lengths hp 0 0 false (hw 0) hD0 (by simp)
  have hP : P = V + a * t := by
    simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using hlength.1
  have hP' : P = b * y + m * l := hlength.2
  let B := (1 - W) ^ (s / p)
  let L := (1 - W) ^ (1 / p)
  have hL : 0 ≤ L := Real.rpow_nonneg (sub_nonneg.mpr hW'.2) _
  have hpair : R * L ≤ P := by
    have h1 := mul_le_mul_of_nonneg_left hpowers.1 (Y.input_pos 1).le
    have h2 := mul_le_mul_of_nonneg_left hpowers.2.1 (Y.input_pos 2).le
    dsimp only [R, b, m, L] at *
    nlinarith only [h1, h2, hP']
  have hpairPower := Real.rpow_le_rpow (mul_nonneg hRpos.le hL) hpair hs0.le
  have hLp : L ^ s = B := by
    dsimp only [L, B]
    rw [← Real.rpow_mul (sub_nonneg.mpr hW'.2)]
    congr 1
    ring
  rw [Real.mul_rpow hRpos.le hL, hLp] at hpairPower
  have hk' := sharpReciprocal_low_charge_ratio hp hp3
  have hk : k ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [k]; linarith only [hk'.1], hk'.2.le⟩
  have hconv := corner_negative_angular_lower hs.le h0.2.1 (h0.2.2.1 0).1
    ⟨(Y.input_pos 0).le, Y.input_le_one 0⟩ hk
  rw [← hP] at hconv
  have hco : 0 ≤ k * (2 : ℝ) ^ (1 - s) :=
    mul_nonneg hk.1 (Real.rpow_pos_of_pos (by norm_num) _).le
  have hpaid := mul_le_mul_of_nonneg_left hpairPower hco
  have hangular := Y.column_head_angular hp 0 0 false (hw 0) hD0 (by simp)
  simp only [Fin.sum_univ_three, Bool.false_eq_true, ↓reduceIte, sub_zero] at hangular
  change k * V ^ s + (t ^ s + y ^ s + l ^ s) = 1 + k at hangular
  change 1 + B * (1 + k * (2 : ℝ) ^ (1 - s) * R ^ s) ≤ 1 + k
  nlinarith only [hconv, hpaid, hangular, hpowers.2.2]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

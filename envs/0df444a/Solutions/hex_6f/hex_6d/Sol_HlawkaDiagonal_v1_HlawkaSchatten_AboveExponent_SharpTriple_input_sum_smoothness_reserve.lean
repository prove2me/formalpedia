-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.input_sum_smoothness_reserve
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T01:12:22.953329+00:00
-- url     : https://prove2.me/submissions/efbba21b-1f4b-443f-be69-23571727b44e

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_ca.hex_99.Def_HlawkaDiagonal_v1_Data_FinalSupport_DiagonalConstruction_ScalarBounds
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
import Theorems.hex_de.hex_cc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_two_point_norm_square_upper
import Theorems.hex_ea.hex_d4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_pair_sum_div_input_le_envelope
import Theorems.hex_70.hex_95.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_scalarEnvelopeRoot_scaled_inverse
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
import Theorems.hex_b7.hex_5e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_zero
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus
/-- The original weighted-Popoviciu square bound follows for the actual sharp triple. -/
private theorem SharpTriple.popoviciu_square_smoothness {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) :
    let S := inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
    let P := pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
    P ^ 2 ≤ (S + 1) ^ 2 + (p - 1) * (S - 1) ^ 2 := by
  let S := inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  let P := pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  have hp2 : 2 < p := two_lt_criticalExponent.trans hp
  have hp1 : 1 < p := by linarith only [hp2]
  have hp0 : 0 < p := by linarith only [hp2]
  have hS1 : 1 < S := Y.input_sum_gt_one
  have hS0 : 0 < S := zero_lt_one.trans hS1
  have hn (i : Fin 3) : Y.inputs i ≠ 0 := by
    intro hh
    have hpos := Y.input_pos i
    rw [hh, lpNorm_zero hp0] at hpos
    exact (lt_irrefl 0) hpos
  have ht : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0 + Y.inputs 1 + Y.inputs 2) = 1 := by
    simpa only [stationarityTotal, Fin.sum_univ_three] using Y.total_one
  have he := pair_sum_div_input_le_envelope hp1 (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
    (hn 0) (hn 1) (hn 2)
  rw [ht] at he
  change P / S ≤ 2 * scalarEnvelopeRoot p (1 / S) at he
  have hscaled := scalarEnvelopeRoot_scaled_inverse hp0 hS0
  have hP : P ≤ 2 * (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (![S, 1] : Fin 2 → ℝ) / (2 : ℝ) ^ (1 / p)) := by
    calc
      P ≤ (2 * scalarEnvelopeRoot p (1 / S)) * S := (div_le_iff₀ hS0).mp he
      _ = 2 * (S * scalarEnvelopeRoot p (1 / S)) := by ring
      _ = _ := by rw [hscaled]
  have hP0 : 0 ≤ P := by
    dsimp only [P, pairSizeSum]
    exact add_nonneg (add_nonneg (lpNorm_nonneg p _) (lpNorm_nonneg p _)) (lpNorm_nonneg p _)
  have hsq := pow_le_pow_left₀ hP0 hP 2
  have hsquare : P ^ 2 ≤ 4 * (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (![S, 1] : Fin 2 → ℝ) ^ 2 / ((2 : ℝ) ^ (1 / p)) ^ 2) := by
    convert! hsq using 1 <;> rw [mul_pow, div_pow] <;> norm_num
  let c := (S + 1) / 2
  let y := (S - 1) / 2
  have hc : 0 < c := by dsimp only [c]; linarith only [hS0]
  have hy : 0 ≤ y := by dsimp only [y]; linarith only [hS1]
  have hvec : (![c + y, c - y] : Fin 2 → ℝ) = ![S, 1] := by
    ext i
    fin_cases i <;> simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_fin_one] <;>
      dsimp only [c, y] <;> ring
  have hmean := two_point_norm_square_upper hp2 hc hy
  rw [hvec] at hmean
  have hfinal := hsquare.trans (mul_le_mul_of_nonneg_left hmean (by norm_num : (0 : ℝ) ≤ 4))
  change P ^ 2 ≤ (S + 1) ^ 2 + (p - 1) * (S - 1) ^ 2
  convert! hfinal using 1 <;> dsimp only [c, y] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus
/-- The original positive denominator and strict input-sum reserve are actual consequences. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) :
    let s := p - 1
    let delta := 1 - sharpReciprocal p
    let S := inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
    0 < s - 2 * delta - delta ^ 2 ∧
      4 * delta / (s - 2 * delta - delta ^ 2) ≤ S - 1 ∧ 4 * delta / s < S - 1 := by
  let s := p - 1
  let delta := 1 - sharpReciprocal p
  let S := inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  let P := pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y.inputs 0) (Y.inputs 1) (Y.inputs 2)
  let L := S - 1
  let den := s - 2 * delta - delta ^ 2
  have hL : 0 < L := sub_pos.mpr Y.input_sum_gt_one
  have hd : 0 < delta := sub_pos.mpr (sharpReciprocal_pos_and_lt_one hp).2
  have hs : 0 < s := by dsimp only [s]; linarith only [two_lt_criticalExponent, hp]
  have hcost : P = S + 1 + delta * L := by
    have hh := Y.cost_eq
    rw [Y.total_one, mul_one] at hh
    change P = (2 - sharpReciprocal p) * S + sharpReciprocal p at hh
    dsimp only [delta, L]
    nlinarith only [hh]
  have hbound := Y.popoviciu_square_smoothness hp
  change P ^ 2 ≤ (S + 1) ^ 2 + s * (S - 1) ^ 2 at hbound
  rw [hcost] at hbound
  have hSL : S = L + 1 := by dsimp only [L]; ring
  rw [hSL] at hbound
  have hpaid : 4 * delta ≤ den * L := by
    apply (mul_le_mul_iff_right₀ hL).mp
    dsimp only [den]
    nlinarith only [hbound]
  have hden : 0 < den := by
    by_contra hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hL.le
    nlinarith only [hpaid, hd, hh]
  have hfrac : 4 * delta / den ≤ L := (div_le_iff₀ hden).mpr (by nlinarith only [hpaid])
  have hdenS : den < s := by dsimp only [den]; nlinarith only [hd, sq_nonneg delta]
  have hstrict := div_lt_div_of_pos_left (show 0 < 4 * delta by positivity) hden hdenS
  exact ⟨hden, hfrac, hstrict.trans_le hfrac⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

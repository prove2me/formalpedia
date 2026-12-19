-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.entropyGradientScore_Lq
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:50:35.134201+00:00
-- url     : https://prove2.me/submissions/a0423ac8-a171-4b06-9f25-720680ee8273

import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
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
import Theorems.hex_80.hex_e9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_entropyGradientScore_L1
import Theorems.hex_41.hex_17.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_entropyGradientScore_L2_sq
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Original weighted entropy-score interpolation with no moment hypotheses. -/
theorem _root_.solution {p : ℝ} (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4))
    (r : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) :
    (∑ i, r i * |entropyGradientScore p r i| ^ (p / (p - 1))) ^ ((p - 1) / p) ≤
      (33 / 50 : ℝ) * (46 / 33 : ℝ) ^ (2 / p) := by
  have hp2 : 2 < p := by linarith only [hp.1]
  have hp0 : 0 < p := by linarith only [hp2]
  have hp1 : 0 < p - 1 := by linarith only [hp2]
  let s : ℝ := (p - 2) / (p - 1)
  let t : ℝ := 1 / (p - 1)
  let q : ℝ := p / (p - 1)
  let u : ℝ := (p - 1) / p
  let c : ℝ := 33 / 50
  let d : ℝ := 23 / 25
  let D : ℝ := c ^ s * d ^ (2 * t)
  have hs0 : 0 < s := div_pos (sub_pos.mpr hp2) hp1
  have ht0 : 0 < t := one_div_pos.mpr hp1
  have hq0 : 0 < q := div_pos hp0 hp1
  have hu0 : 0 < u := div_pos hp1 hp0
  have hc0 : 0 < c := by norm_num [c]
  have hd0 : 0 < d := by norm_num [d]
  have hD0 : 0 < D := mul_pos (Real.rpow_pos_of_pos hc0 s) (Real.rpow_pos_of_pos hd0 (2 * t))
  have hst : s + t = 1 := by dsimp only [s, t]; field_simp [hp1.ne']; ring
  have hsq : s + 2 * t = q := by dsimp only [s, t, q]; field_simp [hp1.ne']; ring
  have hpoint {x : ℝ} (hx : 0 ≤ x) :
      x ^ q ≤ D * (s * (x / c) + t * (x ^ 2 / d ^ 2)) := by
    have hgeom := Real.geom_mean_le_arith_mean2_weighted hs0.le ht0.le
      (div_nonneg hx hc0.le) (div_nonneg (sq_nonneg x) (sq_nonneg d)) hst
    have he : (x / c) ^ s * (x ^ 2 / d ^ 2) ^ t = x ^ q / D := by
      rw [Real.div_rpow hx hc0.le, Real.div_rpow (sq_nonneg x) (sq_nonneg d)]
      have hx2 : (x ^ (2 : ℕ)) ^ t = x ^ (2 * t) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
        norm_num
      have hd2 : (d ^ (2 : ℕ)) ^ t = d ^ (2 * t) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
        norm_num
      rw [hx2, hd2, div_mul_div_comm]
      dsimp only [D]
      congr 1
      by_cases hx0 : x = 0
      · subst x
        rw [Real.zero_rpow hs0.ne', Real.zero_rpow (mul_pos (by norm_num) ht0).ne',
          Real.zero_rpow hq0.ne']
        norm_num
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        rw [← Real.rpow_add hxpos, hsq]
    rw [he] at hgeom
    convert! (div_le_iff₀ hD0).mp hgeom using 1 <;> ring
  have hL1 : (∑ i, r i * |entropyGradientScore p r i|) / c ≤ 1 :=
    (div_le_iff₀ hc0).mpr (by simpa only [one_mul, c] using entropyGradientScore_L1 hp r hr hs)
  have hL2 : (∑ i, r i * |entropyGradientScore p r i| ^ (2 : ℕ)) / d ^ (2 : ℕ) ≤ 1 :=
    (div_le_iff₀ (sq_pos_of_pos hd0)).mpr (by
      simpa only [one_mul, d, sq_abs] using entropyGradientScore_L2_sq hp r hr hs)
  have hmean : s * ((∑ i, r i * |entropyGradientScore p r i|) / c) +
      t * ((∑ i, r i * |entropyGradientScore p r i| ^ (2 : ℕ)) / d ^ (2 : ℕ)) ≤ 1 := by
    calc
      _ ≤ s * 1 + t * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hL1 hs0.le) (mul_le_mul_of_nonneg_left hL2 ht0.le)
      _ = 1 := by simpa only [mul_one] using hst
  have hsum : (∑ i, r i * |entropyGradientScore p r i| ^ q) ≤ D := by
    calc
      _ ≤ ∑ i, r i * (D * (s * (|entropyGradientScore p r i| / c) +
          t * (|entropyGradientScore p r i| ^ (2 : ℕ) / d ^ (2 : ℕ)))) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint (abs_nonneg _)) (hr i))
      _ = D * (s * ((∑ i, r i * |entropyGradientScore p r i|) / c) +
          t * ((∑ i, r i * |entropyGradientScore p r i| ^ (2 : ℕ)) / d ^ (2 : ℕ))) := by
        simp only [Fin.sum_univ_three]
        ring
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left hmean hD0.le
      _ = D := mul_one D
  have hsum0 : 0 ≤ ∑ i, r i * |entropyGradientScore p r i| ^ q :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hr i) (Real.rpow_nonneg (abs_nonneg _) q))
  have hroot := Real.rpow_le_rpow hsum0 hsum hu0.le
  have hsu : s * u = 1 - 2 / p := by
    dsimp only [s, u]
    field_simp [hp1.ne', hp0.ne']
  have htu : (2 * t) * u = 2 / p := by
    dsimp only [t, u]
    field_simp [hp1.ne', hp0.ne']
  have hDroot : D ^ u = (33 / 50 : ℝ) * (46 / 33 : ℝ) ^ (2 / p) := by
    dsimp only [D]
    rw [Real.mul_rpow (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg hd0.le _),
      ← Real.rpow_mul hc0.le, ← Real.rpow_mul hd0.le, hsu, htu,
      Real.rpow_sub hc0, Real.rpow_one]
    rw [show (46 / 33 : ℝ) = d / c by norm_num [d, c], Real.div_rpow hd0.le hc0.le]
    dsimp only [c, d]
    ring
  rw [hDroot] at hroot
  exact hroot
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

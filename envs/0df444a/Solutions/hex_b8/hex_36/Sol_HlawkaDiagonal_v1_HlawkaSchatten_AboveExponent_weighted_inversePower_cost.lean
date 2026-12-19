-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.weighted_inversePower_cost
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:19:52.485624+00:00
-- url     : https://prove2.me/submissions/006a3c0f-7a60-453d-888f-51718a08252c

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
import Theorems.hex_fb.hex_a8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_weighted_inversePower_shift
import Theorems.hex_92.hex_ff.Thm_HlawkaSchatten_powerGradient_eq_signedPower
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem abs_power_line {q : ℝ} (hq : 1 < q) (t r u : ℝ) :
    HasDerivAt (fun v : ℝ => |t - v * r| ^ q)
      (-q * r * _root_.HlawkaSchatten.powerGradient q (t - u * r)) u := by
  have hd := (hasDerivAt_abs_rpow (t - u * r) hq).comp u
    ((hasDerivAt_const u t).sub ((hasDerivAt_id u).mul_const r))
  simp only [_root_.HlawkaSchatten.powerGradient, id_eq, one_mul, zero_sub] at hd ⊢
  convert! hd using 1; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The primitive of the scalar inverse-power comparison, with all residual zeros retained. -/
theorem _root_.solution {s a b x y r : ℝ} (hs : 1 < s)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hC : a * x + b * y ≤ 1)
    (hcase : (0 < r ∧ r < 1 ∧ x ≤ 1 ∧ y ≤ 1) ∨
      (0 ≤ r ∧ r ≤ 1 ∧ 0 < x ^ s - r ∧ 0 < y ^ s - r) ∨ r < 0) :
    a * (x ^ (s + 1) - |x ^ s - r| ^ ((s + 1) / s)) +
        b * (y ^ (s + 1) - |y ^ s - r| ^ ((s + 1) / s)) ≤
      1 - |1 - r| ^ ((s + 1) / s) +
        ((s + 1) / s) * ((a * x + b * y) - 1) * r := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  let q := (s + 1) / s
  let C := a * x + b * y
  have hq : 1 < q := (lt_div_iff₀ hs0).mpr (by linarith)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqminus : q - 1 = 1 / s := by
    dsimp only [q]
    field_simp [hs0.ne']
    ring
  have hsq : s * q = s + 1 := by
    dsimp only [q]
    field_simp [hs0.ne']
  let f : ℝ → ℝ := fun u => a * |x ^ s - u * r| ^ q + b * |y ^ s - u * r| ^ q -
    |1 - u * r| ^ q + q * (C - 1) * r * u
  let g : ℝ → ℝ := fun u => q *
    (r * (_root_.HlawkaSchatten.signedPower (1 / s) (1 - u * r) + C - 1) -
      r * (a * _root_.HlawkaSchatten.signedPower (1 / s) (x ^ s - u * r) +
        b * _root_.HlawkaSchatten.signedPower (1 / s) (y ^ s - u * r)))
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    have h := (((abs_power_line hq (x ^ s) r u).const_mul a).add
      ((abs_power_line hq (y ^ s) r u).const_mul b)).sub (abs_power_line hq 1 r u)
    have hlin := (hasDerivAt_id u).const_mul (q * (C - 1) * r)
    have hsum := h.add hlin
    simp only [_root_.HlawkaSchatten.powerGradient_eq_signedPower, hqminus, id_eq, mul_one] at hsum
    dsimp only [f, g]
    convert! hsum using 1; ring
  have hdiff : Differentiable ℝ f := fun u => (hd u).differentiableAt
  have hnonneg (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ g u := by
    have h := weighted_inversePower_shift hs ha hb hab hx hy hC hu.1 hu.2 hcase
    exact mul_nonneg hq0.le (sub_nonneg.mpr h)
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hdiff.continuous.continuousOn
      (fun u _ => (hd u).hasDerivWithinAt) (fun u hu => hnonneg u (interior_subset hu))
  have h01 := hmono (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num) (by norm_num)
  dsimp only [f] at h01
  simp only [zero_mul, sub_zero, one_mul, mul_zero, add_zero, abs_one, Real.one_rpow,
    abs_of_pos (Real.rpow_pos_of_pos hx s), abs_of_pos (Real.rpow_pos_of_pos hy s)] at h01
  rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le, hsq] at h01
  change a * (x ^ (s + 1) - |x ^ s - r| ^ q) +
      b * (y ^ (s + 1) - |y ^ s - r| ^ q) ≤ 1 - |1 - r| ^ q + q * (C - 1) * r
  linarith only [h01]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

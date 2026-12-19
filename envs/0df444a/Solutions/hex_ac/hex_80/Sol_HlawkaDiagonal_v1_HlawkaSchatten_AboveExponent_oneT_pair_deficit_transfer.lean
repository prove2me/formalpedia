-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_pair_deficit_transfer
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:20:19.091573+00:00
-- url     : https://prove2.me/submissions/ca88eac3-40a2-403d-84ca-e57a452f5edf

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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem positive_quadratic {L k Q x : ℝ} (hkQ : k < Q)
    (hdisc : (L + Q - k) ^ 2 < 4 * (Q - k)) :
    Q * x * (1 - x) ≤ 1 - (L - k * (1 - x)) * x := by
  let f := 1 - (L - k * (1 - x)) * x - Q * x * (1 - x)
  have hid : 4 * (Q - k) * f =
      (2 * (Q - k) * x - (L + Q - k)) ^ 2 + 4 * (Q - k) - (L + Q - k) ^ 2 := by
    dsimp only [f]
    ring
  have hf : 0 < f := by
    by_contra h
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (by linarith only [hkQ] : 0 ≤ 4 * (Q - k)) (le_of_not_gt h)
    nlinarith only [hid, hdisc, sq_nonneg (2 * (Q - k) * x - (L + Q - k)), hm]
  dsimp only [f] at hf
  linarith only [hf]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The actual minimum-length deficit pays either branch of the original scalar-envelope transfer. -/
theorem _root_.solution {L k Q i x z t Y D b m d : ℝ}
    (hL : L < 1) (hkL : k ≤ L) (hi : 0 ≤ i) (hik : i ≤ k)
    (hQ : 0 < Q) (hkQ : k < Q) (hdisc : (L + Q - k) ^ 2 < 4 * (Q - k))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) x)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hgeom : m * (x - z) = b * (t - x) + d * x)
    (hdef : min b m * (i / Q) ≤ d)
    (henv : Y ≤ 1 - L + D + (L - (k - i) * (1 - x)) * x +
      (L - (L - (k - i) * (1 - x))) * t +
      (1 - (L - (k - i) * (1 - x)) * x) * (i / Q))
    (henv0 : Y ≤ 1 - L + D + (L - k * (1 - x)) * x +
      (L - (L - k * (1 - x))) * t) :
    m * (x - z) * (L - (k - i) * (1 - x)) ≤
      b * (L * (t - Y) + (1 - L) * (1 - Y) + D) + d := by
  let rho := L - (k - i) * (1 - x)
  let rho0 := L - k * (1 - x)
  let C := L * (t - Y) + (1 - L) * (1 - Y) + D
  have hk : 0 ≤ k := hi.trans hik
  have hL0 : 0 ≤ L := hk.trans hkL
  have hrho0 : 0 ≤ rho0 := by
    have hp := mul_le_mul_of_nonneg_left (by linarith only [hx.1] : 1 - x ≤ 1) hk
    dsimp only [rho0]
    nlinarith only [hp, hkL]
  have hrho : 0 ≤ rho := by
    have hp := mul_le_mul_of_nonneg_left (by linarith only [hx.1] : 1 - x ≤ 1) (sub_nonneg.mpr hik)
    dsimp only [rho]
    nlinarith only [hp, hkL, hi]
  have hrhoL : rho ≤ L := by
    dsimp only [rho]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hik) (sub_nonneg.mpr hx.2))
  have hrho0L : rho0 ≤ L := by
    dsimp only [rho0]
    exact sub_le_self _ (mul_nonneg hk (sub_nonneg.mpr hx.2))
  have hfactor : 0 ≤ 1 - rho * x := by
    have hh := mul_le_mul_of_nonneg_left hx.2 hrho
    nlinarith only [hh, hrhoL, hL]
  have hfactor0 : 0 ≤ 1 - rho0 * x := by
    have hh := mul_le_mul_of_nonneg_left hx.2 hrho0
    nlinarith only [hh, hrho0L, hL]
  have henvC : rho * (t - x) - (1 - rho * x) * (i / Q) ≤ C := by
    dsimp only [C, rho]
    nlinarith only [henv]
  have henvC0 : rho0 * (t - x) ≤ C := by
    dsimp only [C, rho0]
    nlinarith only [henv0]
  change m * (x - z) * rho ≤ b * C + d
  by_cases hfirst : b * (i / Q) ≤ d
  · have hbase := mul_le_mul_of_nonneg_left henvC hb
    have hpay := mul_nonneg hfactor (sub_nonneg.mpr hfirst)
    have hgeometric := congrArg (fun v : ℝ => rho * v) hgeom
    nlinarith only [hbase, hpay, hgeometric]
  · have hsecond : m * (i / Q) ≤ d := by
      rcases le_total b m with hbm | hmb
      · have hh : b * (i / Q) ≤ d := by simpa only [min_eq_left hbm] using hdef
        exact (hfirst hh).elim
      · simpa only [min_eq_right hmb] using hdef
    have hquad := positive_quadratic (x := x) hkQ hdisc
    have hnonneg := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hx.2)
    have hcut : Q * ((x - z) * (1 - x)) ≤ 1 - rho0 * x := by
      have hh := mul_nonneg (mul_nonneg hQ.le hz.1) (sub_nonneg.mpr hx.2)
      dsimp only [rho0]
      nlinarith only [hquad, hh]
    have hmi : 0 ≤ m * i := mul_nonneg hm hi
    have hscaled := mul_le_mul_of_nonneg_left hcut hmi
    have hcorrection : m * i * ((x - z) * (1 - x)) ≤ (1 - rho0 * x) * m * (i / Q) := by
      rw [show (1 - rho0 * x) * m * (i / Q) = ((1 - rho0 * x) * m * i) / Q by ring]
      apply (le_div_iff₀ hQ).mpr
      nlinarith only [hscaled]
    have hpaid := mul_le_mul_of_nonneg_left hsecond hfactor0
    have hbase := mul_le_mul_of_nonneg_left henvC0 hb
    have hgeometric := congrArg (fun v : ℝ => rho0 * v) hgeom
    have hrhoRel : rho = rho0 + i * (1 - x) := by dsimp only [rho, rho0]; ring
    rw [hrhoRel]
    nlinarith only [hcorrection, hpaid, hbase, hgeometric]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

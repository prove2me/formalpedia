-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.convex_le_quadratic_of_endpoint_reserve
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:19:46.983439+00:00
-- url     : https://prove2.me/submissions/f5118d24-4996-4232-b075-d0a8f1ecc6d0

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

/-- A quadratic chord reserve at both endpoints pays an entire closed interval. -/
theorem _root_.solution {f : ℝ → ℝ} {a b A B C x : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hA : 0 ≤ A)
    (ha : f a ≤ A * a ^ 2 + B * a + C - A * (b - a) ^ 2 / 4)
    (hb : f b ≤ A * b ^ 2 + B * b + C - A * (b - a) ^ 2 / 4)
    (hx : x ∈ Set.Icc a b) : f x ≤ A * x ^ 2 + B * x + C := by
  have hab : a ≤ b := hx.1.trans hx.2
  rcases eq_or_lt_of_le hab with he | he
  · subst b
    have hxa : x = a := le_antisymm hx.2 hx.1
    subst x
    simpa using ha
  · have hd : 0 < b - a := sub_pos.mpr he
    let theta := (b - x) / (b - a)
    let eta := (x - a) / (b - a)
    let E := A * (b - a) ^ 2 / 4
    let R := fun t : ℝ => A * t ^ 2 + B * t + C
    have ht : 0 ≤ theta := div_nonneg (sub_nonneg.mpr hx.2) hd.le
    have het : 0 ≤ eta := div_nonneg (sub_nonneg.mpr hx.1) hd.le
    have hsum : theta + eta = 1 := by dsimp only [theta, eta]; field_simp [hd.ne']; ring
    have hpoint : theta * a + eta * b = x := by
      dsimp only [theta, eta]
      field_simp [hd.ne']
      <;> ring
    have hconv := hf.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ht het hsum
    simp only [smul_eq_mul, hpoint] at hconv
    have hbound : f x ≤ theta * (R a - E) + eta * (R b - E) :=
      hconv.trans (add_le_add (mul_le_mul_of_nonneg_left ha ht) (mul_le_mul_of_nonneg_left hb het))
    have hchord : theta * R a + eta * R b - R x = A * (x - a) * (b - x) := by
      dsimp only [theta, eta, R]
      field_simp [hd.ne']
      <;> ring
    have hproduct : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
      nlinarith only [sq_nonneg (2 * x - a - b)]
    have hscaled := mul_le_mul_of_nonneg_left hproduct hA
    have hid : theta * (R a - E) + eta * (R b - E) =
        R x + A * (x - a) * (b - x) - E := by
      calc
        _ = (theta * R a + eta * R b) - (theta + eta) * E := by ring
        _ = _ := by rw [hsum]; nlinarith only [hchord]
    rw [hid] at hbound
    change f x ≤ R x
    dsimp only [E] at hbound
    nlinarith only [hbound, hscaled]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

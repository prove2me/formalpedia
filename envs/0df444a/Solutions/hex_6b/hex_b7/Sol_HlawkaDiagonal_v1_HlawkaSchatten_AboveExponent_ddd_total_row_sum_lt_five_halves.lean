-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.ddd_total_row_sum_lt_five_halves
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:34:19.51105+00:00
-- url     : https://prove2.me/submissions/5d1ab087-b624-47ad-809d-b922116e6169

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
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
import Theorems.hex_a4.hex_49.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_rpow_three_lt_three_halves
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open scoped BigOperators
/-- The missing head mass pays at most one unit of the total row. -/
private theorem ddd_missing_head_row_le_one {ell : ℝ} (hell : 0 < ell)
    (z y : Fin 3 → ℝ) (hz : ∀ i, z i ≤ 1)
    (hmass : 3 - ell ≤ ∑ i, z i) (hcharge : ∀ i, ell * y i ≤ 1) :
    (∑ i, (1 - z i) * y i) ≤ 1 := by
  have hpoint (i : Fin 3) : ell * ((1 - z i) * y i) ≤ 1 - z i := by
    have h := mul_le_mul_of_nonneg_left (hcharge i) (sub_nonneg.mpr (hz i))
    nlinarith only [h]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpoint i
  have hrest : (∑ i : Fin 3, (1 - z i)) = 3 - ∑ i, z i := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [← Finset.mul_sum, hrest] at hsum
  nlinarith only [hsum, hmass, hell]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open scoped BigOperators
/-- The explicit total-row reserve keeps the original quantitative power term. -/
private theorem ddd_total_row_sum_le {p ell : ℝ} (hp : 0 < p) (hell : 0 < ell)
    (z y : Fin 3 → ℝ) (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    (hmass : 3 - ell ≤ ∑ i, z i) (hcharge : ∀ i, ell * y i ≤ 1)
    (hsupport : (∑ i, z i * y i) ≤ (∑ i, z i) ^ (1 / p)) :
    (∑ i, y i) ≤ (3 : ℝ) ^ (1 / p) + 1 := by
  have hrest := ddd_missing_head_row_le_one hell z y hz1 hmass hcharge
  have hD0 : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => hz0 i
  have hD3 : (∑ i, z i) ≤ 3 := by
    have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hz1 i
    simpa using hh
  have hpower := Real.rpow_le_rpow hD0 hD3 (one_div_pos.mpr hp).le
  have he : (∑ i, y i) = (∑ i, z i * y i) + ∑ i, (1 - z i) * y i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith only [he, hsupport, hrest, hpower]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open scoped BigOperators
/-- The threshold gives the strict bound needed by the peak proof. -/
theorem _root_.solution {p ell : ℝ} (hp : criticalExponent < p)
    (hell : 0 < ell) (z y : Fin 3 → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1)
    (hmass : 3 - ell ≤ ∑ i, z i) (hcharge : ∀ i, ell * y i ≤ 1)
    (hsupport : (∑ i, z i * y i) ≤ (∑ i, z i) ^ (1 / p)) :
    (∑ i, y i) < 5 / 2 := by
  have hp0 : 0 < p := by linarith only [two_lt_criticalExponent, hp]
  have hsum := ddd_total_row_sum_le hp0 hell z y hz0 hz1 hmass hcharge hsupport
  have hroot := rpow_three_lt_three_halves hp
  linarith only [hsum, hroot]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

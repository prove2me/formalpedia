-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_side_cubic_bound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:19:43.411547+00:00
-- url     : https://prove2.me/submissions/f27a55fd-2bb2-4c42-8638-86a26b1363c0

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

/-- The original cubic AM-GM barrier follows from exact cubic and squared coefficient tests. -/
private theorem oneT_cubic_barrier {M N A B sigma R : ℝ} (hM : 0 < M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hMcube : 64 * A ^ 3 ≤ 243 * M)
    (hNsquare : B ^ 2 ≤ N) (hcoeff : 1 < A + B + sigma) (hR : 0 ≤ R) :
    (1 - sigma) * R ^ 2 < M + N * R + R ^ 3 := by
  rcases eq_or_lt_of_le hR with he | he
  · subst R
    nlinarith only [hM]
  · have hSOS := mul_nonneg (sq_nonneg (9 * R - 8 * A))
      (by linarith only [hR, hA] : 0 ≤ 9 * R + 4 * A)
    have hid : (9 * R - 8 * A) ^ 2 * (9 * R + 4 * A) =
        729 * R ^ 3 - 972 * A * R ^ 2 + 256 * A ^ 3 := by ring
    have hfirst : A * R ^ 2 ≤ M + (3 / 4) * R ^ 3 := by
      nlinarith only [hSOS, hid, hMcube]
    have hSOS2 := mul_nonneg hR (sq_nonneg (R - 2 * B))
    have hNs := mul_le_mul_of_nonneg_right hNsquare hR
    have hsecond : B * R ^ 2 ≤ N * R + (1 / 4) * R ^ 3 := by
      nlinarith only [hSOS2, hNs]
    have hstrict := mul_lt_mul_of_pos_right hcoeff (sq_pos_of_pos he)
    nlinarith only [hfirst, hsecond, hstrict]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original side cubic is strict for every nonnegative R under its unchanged exact coefficient guards. -/
theorem _root_.solution {a b c D A B R : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hcb : c < b)
    (hD : 0 < D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMcube : 64 * A ^ 3 ≤ 243 * (D * (b ^ 2 - c ^ 2) / (2 * a ^ 3)))
    (hNsquare : B ^ 2 ≤ D * b / a ^ 2) (hcoeff : 1 < A + B + D / (2 * a)) (hR : 0 ≤ R) :
    2 * a ^ 3 * R ^ 2 * (1 - R) < D * ((b + a * R) ^ 2 - c ^ 2) := by
  let M := D * (b ^ 2 - c ^ 2) / (2 * a ^ 3)
  let N := D * b / a ^ 2
  let sigma := D / (2 * a)
  have hb : 0 < b := hc.trans_lt hcb
  have hbase : 0 < b ^ 2 - c ^ 2 := by
    have hh := mul_pos (sub_pos.mpr hcb) (add_pos_of_pos_of_nonneg hb hc)
    nlinarith only [hh]
  have hM : 0 < M := div_pos (mul_pos hD hbase) (mul_pos (by norm_num) (pow_pos ha 3))
  have hbar := oneT_cubic_barrier hM hA hB hMcube hNsquare hcoeff hR
  have hid : D * ((b + a * R) ^ 2 - c ^ 2) - 2 * a ^ 3 * R ^ 2 * (1 - R) =
      2 * a ^ 3 * (M + N * R + R ^ 3 - (1 - sigma) * R ^ 2) := by
    dsimp only [M, N, sigma]
    field_simp [ha.ne']
    <;> ring
  have hpos := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos ha 3)) (sub_pos.mpr hbar)
  nlinarith only [hid, hpos]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

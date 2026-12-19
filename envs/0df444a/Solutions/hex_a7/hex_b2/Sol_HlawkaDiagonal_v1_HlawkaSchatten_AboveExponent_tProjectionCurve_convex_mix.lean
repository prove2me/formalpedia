-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.tProjectionCurve_convex_mix
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:38:54.097542+00:00
-- url     : https://prove2.me/submissions/7d05e8c2-16a0-4e65-936c-0c7702351c76

import Definitions.hex_9f.hex_1a.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionConvexity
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
import Theorems.hex_cd.hex_87.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_add
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten.DiagonalConstruction
/-- The original T projection curve is exactly a two-coordinate norm, including G=0 or1. -/
private theorem tProjectionCurve_eq_lpNorm {s G H : ℝ} (hs : 0 < s)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hH : 0 ≤ H) :
    tProjectionCurve s G H =
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm s (![G ^ (1 / s), (1 - G) ^ (1 / s) * H] : Fin 2 → ℝ) := by
  have hA : 0 ≤ 1 - G := sub_nonneg.mpr hG.2
  have hfirst : |G ^ (1 / s)| ^ s = G := by
    rw [abs_of_nonneg (Real.rpow_nonneg hG.1 _), ← Real.rpow_mul hG.1,
      one_div_mul_cancel hs.ne', Real.rpow_one]
  have hsecond : |(1 - G) ^ (1 / s) * H| ^ s = (1 - G) * H ^ s := by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hA _) hH),
      Real.mul_rpow (Real.rpow_nonneg hA _) hH, ← Real.rpow_mul hA,
      one_div_mul_cancel hs.ne', Real.rpow_one]
  simp only [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, hfirst, hsecond]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten.DiagonalConstruction
/-- The original T projection is convex in its diagonal coordinate on the entire nonnegative ray. -/
theorem _root_.solution {s G H K a b : ℝ} (hs : 1 ≤ s)
    (hG : G ∈ Set.Icc (0 : ℝ) 1) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    tProjectionCurve s G (a * H + b * K) ≤
      a * tProjectionCurve s G H + b * tProjectionCurve s G K := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hmix : 0 ≤ a * H + b * K := add_nonneg (mul_nonneg ha hH) (mul_nonneg hb hK)
  rw [tProjectionCurve_eq_lpNorm hs0 hG hmix, tProjectionCurve_eq_lpNorm hs0 hG hH,
    tProjectionCurve_eq_lpNorm hs0 hG hK]
  have he : (![G ^ (1 / s), (1 - G) ^ (1 / s) * (a * H + b * K)] : Fin 2 → ℝ) =
      a • ![G ^ (1 / s), (1 - G) ^ (1 / s) * H] +
        b • ![G ^ (1 / s), (1 - G) ^ (1 / s) * K] := by
    ext i
    fin_cases i
    · change G ^ (1 / s) = a * G ^ (1 / s) + b * G ^ (1 / s)
      calc
        _ = (a + b) * G ^ (1 / s) := by rw [hab, one_mul]
        _ = _ := by ring
    · change (1 - G) ^ (1 / s) * (a * H + b * K) =
        a * ((1 - G) ^ (1 / s) * H) + b * ((1 - G) ^ (1 / s) * K)
      ring
  rw [he]
  simpa only [lpNorm_smul hs0, abs_of_nonneg ha, abs_of_nonneg hb] using
    lpNorm_add hs (a • (![G ^ (1 / s), (1 - G) ^ (1 / s) * H] : Fin 2 → ℝ))
      (b • (![G ^ (1 / s), (1 - G) ^ (1 / s) * K] : Fin 2 → ℝ))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

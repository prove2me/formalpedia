-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.finitePowerNorm_hasDerivAt_exponent
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:14:18.049856+00:00
-- url     : https://prove2.me/submissions/8fc49831-e882-4431-bb90-55aa77480d95

import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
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
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
import Theorems.hex_b7.hex_5e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_zero
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Filter
open scoped Topology
private theorem exponentPower_hasDerivAt {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) :
    HasDerivAt (fun u : ℝ => a ^ u) (a ^ p * Real.log a) p := by
  rcases eq_or_lt_of_le ha with ha | ha
  · rw [← ha]
    have he : (fun u : ℝ => (0 : ℝ) ^ u) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_gt_nhds hp] with u hu
      exact Real.zero_rpow hu.ne'
    simpa only [Real.zero_rpow hp.ne', zero_mul] using
      (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq he
  · convert! (hasDerivAt_id p).const_rpow ha using 1
    simp only [id_eq, mul_one]
    ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Filter
open scoped Topology
/-- The exponent derivative includes all zero-coordinate and zero-vector cases. -/
theorem _root_.solution {p : ℝ} (hp : 0 < p) (x : Fin 3 → ℝ) :
    HasDerivAt (fun u : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm u x)
      (-_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x * threeEntropy (normalizedPowerMass p x) / p ^ 2) p := by
  by_cases hx : x = 0
  · subst x
    have he : (fun u : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm u (0 : Fin 3 → ℝ)) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_gt_nhds hp] with u hu
      exact lpNorm_zero hu
    simpa only [lpNorm_zero hp, neg_zero, zero_mul, zero_div] using
      (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq he
  let Q (u : ℝ) := ∑ i, |x i| ^ u
  let T := ∑ i, |x i| ^ p * Real.log |x i|
  have hNpos : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x := lpNorm_pos hp hx
  have hNpow : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x ^ p = Q p := by
    simpa only [Q, Real.norm_eq_abs] using lpNorm_rpow hp x
  have hQpos : 0 < Q p := by
    rw [← hNpow]
    exact Real.rpow_pos_of_pos hNpos p
  have hm (i : Fin 3) : normalizedPowerMass p x i = |x i| ^ p / Q p := by
    dsimp only [normalizedPowerMass]
    rw [abs_div, abs_of_pos hNpos, Real.div_rpow (abs_nonneg _) hNpos.le p, hNpow]
  have hHatom (i : Fin 3) : Real.negMulLog (normalizedPowerMass p x i) =
      (|x i| ^ p * Real.log (Q p) - p * (|x i| ^ p * Real.log |x i|)) / Q p := by
    rw [hm]
    by_cases hi : |x i| = 0
    · simp only [hi, Real.zero_rpow hp.ne', zero_div, Real.negMulLog_zero,
        zero_mul, mul_zero, sub_self]
    have hapos : 0 < |x i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hi)
    have hap : 0 < |x i| ^ p := Real.rpow_pos_of_pos hapos p
    rw [Real.negMulLog, Real.log_div hap.ne' hQpos.ne', Real.log_rpow hapos p]
    ring
  have hH : threeEntropy (normalizedPowerMass p x) = Real.log (Q p) - p * T / Q p := by
    unfold threeEntropy
    simp_rw [hHatom]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    change (Q p * Real.log (Q p) - p * T) / Q p = _
    field_simp [hQpos.ne']
  have hQ : HasDerivAt Q T p := by
    dsimp only [Q, T]
    exact HasDerivAt.fun_sum (fun i _ => exponentPower_hasDerivAt hp (abs_nonneg (x i)))
  have hInv : HasDerivAt (fun u : ℝ => 1 / u) (-1 / p ^ 2) p := by
    convert! (hasDerivAt_id p).inv hp.ne' using 1 <;> simp only [one_div]
    funext u
    rfl
  have hraw := hQ.rpow hInv hQpos
  have hroot : Q p ^ (1 / p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x := by
    simp only [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, Q, Real.norm_eq_abs]
  have hd : T * (1 / p) * Q p ^ (1 / p - 1) +
      (-1 / p ^ 2) * Q p ^ (1 / p) * Real.log (Q p) =
      -_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x * threeEntropy (normalizedPowerMass p x) / p ^ 2 := by
    rw [Real.rpow_sub hQpos, Real.rpow_one, hroot, hH]
    field_simp [hp.ne', hQpos.ne']
    ring
  rw [hd] at hraw
  simpa only [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, Q, Real.norm_eq_abs] using hraw
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

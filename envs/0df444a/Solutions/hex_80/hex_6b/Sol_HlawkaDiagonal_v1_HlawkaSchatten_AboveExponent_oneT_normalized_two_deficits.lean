-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_normalized_two_deficits
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:24:30.606954+00:00
-- url     : https://prove2.me/submissions/4066860a-d83e-4722-b1a7-5f05cd15873a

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
import Theorems.hex_73.hex_5a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_coupled_reciprocal_deficits
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem holder_response_lower {s P Q x g : ℝ} (hs : 2 ≤ s)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hx : 0 ≤ x) (hg : 0 ≤ g)
    (hlinear : 1 ≤ P * x + Q * g) :
    1 / (x ^ (s / (s - 1)) + g ^ (s / (s - 1)) + 1 / 2 ^ (1 / (s - 1))) ^ (s - 1) ≤
      (P ^ s + Q ^ s) / (1 + ((P ^ s + Q ^ s) / 2) ^ (1 / (s - 1))) ^ (s - 1) := by
  let e := s - 1
  let r := s / e
  let V := P ^ s + Q ^ s
  let W := x ^ r + g ^ r
  let T := V ^ (1 / e)
  let C := W + 1 / 2 ^ (1 / e)
  let D := 1 + (V / 2) ^ (1 / e)
  have hs1 : 1 < s := by linarith only [hs]
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have he : 0 < e := by dsimp only [e]; linarith only [hs]
  have hr : 0 < r := div_pos hs0 he
  have hV : 0 ≤ V := add_nonneg (Real.rpow_nonneg hP s) (Real.rpow_nonneg hQ s)
  have hW : 0 ≤ W := add_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hg r)
  have hT : 0 ≤ T := Real.rpow_nonneg hV _
  have htwo : 0 < (2 : ℝ) ^ (1 / e) := Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 < C := add_pos_of_nonneg_of_pos hW (one_div_pos.mpr htwo)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hconj : s.HolderConjugate r := .conjExponent hs1
  have hh := Real.inner_le_Lp_mul_Lq Finset.univ (![P, Q] : Fin 2 → ℝ)
    (![x, g] : Fin 2 → ℝ) hconj
  have hh' : 1 ≤ V ^ (1 / s) * W ^ (1 / r) := by
    have hinner : P * x + Q * g ≤ V ^ (1 / s) * W ^ (1 / r) := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, abs_of_nonneg hP,
        abs_of_nonneg hQ, abs_of_nonneg hx, abs_of_nonneg hg] using hh
    exact hlinear.trans hinner
  have hraised := Real.rpow_le_rpow zero_le_one hh' hr.le
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hV _) (Real.rpow_nonneg hW _),
    ← Real.rpow_mul hV, ← Real.rpow_mul hW] at hraised
  have hsr : (1 / s) * r = 1 / e := by dsimp only [r]; field_simp [hs0.ne']
  rw [hsr, one_div_mul_cancel hr.ne', Real.rpow_one] at hraised
  have hTW : 1 ≤ T * W := hraised
  have hDform : D = 1 + T / 2 ^ (1 / e) := by
    dsimp only [D, T]
    rw [Real.div_rpow hV (by norm_num)]
  have hden : D ≤ T * C := by
    rw [hDform]
    dsimp only [C]
    simp only [div_eq_mul_inv, one_mul]
    nlinarith only [hTW]
  have hpow := Real.rpow_le_rpow hD.le hden he.le
  rw [Real.mul_rpow hT hC.le, ← Real.rpow_mul hV,
    one_div_mul_cancel he.ne', Real.rpow_one] at hpow
  have hDp : 0 < D ^ e := Real.rpow_pos_of_pos hD _
  have hCp : 0 < C ^ e := Real.rpow_pos_of_pos hC _
  change 1 / C ^ e ≤ V / D ^ e
  exact (div_le_div_iff₀ hCp hDp).mpr (by simpa only [one_mul, mul_comm] using hpow)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Both normalized own-length deficits dominate the original joint Holder lower bound. -/
theorem _root_.solution {s P Q a b x g : ℝ} (hs : 2 ≤ s)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haQ : a ≤ Q) (hbP : b ≤ P) (hx : 0 ≤ x) (hg : 0 ≤ g)
    (hlinear : 1 ≤ P * x + Q * g) :
    1 / (x ^ (s / (s - 1)) + g ^ (s / (s - 1)) + 1 / 2 ^ (1 / (s - 1))) ^ (s - 1) ≤
      P ^ s / (1 + a ^ (s / (s - 1))) ^ (s - 1) +
      Q ^ s / (1 + b ^ (s / (s - 1))) ^ (s - 1) := by
  have hs0 : 0 < s := by linarith only [hs]
  have he : 0 < s - 1 := by linarith only [hs]
  have hr : 0 ≤ s / (s - 1) := (div_pos hs0 he).le
  have hp := oneT_coupled_reciprocal_deficits (by linarith only [hs] : 1 ≤ s - 1)
    (Real.rpow_nonneg hP s) (Real.rpow_nonneg hQ s)
  rw [← Real.rpow_mul hP, ← Real.rpow_mul hQ] at hp
  have hid : s * (1 / (s - 1)) = s / (s - 1) := by ring
  simp only [hid] at hp
  have hdenA := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + a ^ (s / (s - 1)))
    (add_le_add le_rfl (Real.rpow_le_rpow ha haQ hr)) he.le
  have hdenB := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + b ^ (s / (s - 1)))
    (add_le_add le_rfl (Real.rpow_le_rpow hb hbP hr)) he.le
  have ha' := div_le_div_of_nonneg_left (Real.rpow_nonneg hP s)
    (by positivity : 0 < (1 + a ^ (s / (s - 1))) ^ (s - 1)) hdenA
  have hb' := div_le_div_of_nonneg_left (Real.rpow_nonneg hQ s)
    (by positivity : 0 < (1 + b ^ (s / (s - 1))) ^ (s - 1)) hdenB
  exact (holder_response_lower hs hP hQ hx hg hlinear).trans (hp.trans (add_le_add ha' hb'))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

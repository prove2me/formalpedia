-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.centeredEntropyGradient_dual_bound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T00:10:26.039071+00:00
-- url     : https://prove2.me/submissions/8486ae1a-783d-4843-aded-ef590399ea6e

import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_58.hex_f7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_entropyGradientScore_Lq
import Theorems.hex_c1.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_entropyGradient_interpolationCoefficient
import Theorems.hex_a9.hex_45.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalizedPowerMass_probability
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
import Theorems.hex_b7.hex_5e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_zero
import Theorems.hex_fc.hex_12.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_zero
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem entropy_powerGradient_abs {p : ℝ} (hp : 1 < p) (y : ℝ) :
    |_root_.HlawkaSchatten.powerGradient p y| = |y| ^ (p - 1) := by
  by_cases hy : y = 0
  · subst y
    simp only [powerGradient_zero, abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
  · have hypos : 0 < |y| := abs_pos.mpr hy
    rw [_root_.HlawkaSchatten.powerGradient, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
    nth_rw 2 [← Real.rpow_one |y|]
    rw [← Real.rpow_add hypos]
    congr 1
    ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The original dual-gradient bound keeps every signed vector, including zero. -/
theorem _root_.solution {p : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4)) (x : Fin 3 → ℝ) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm (p / (p - 1)) (centeredEntropyGradient p x) ≤ (13 / 20 : ℝ) * p + 53 / 100 := by
  have hp1 : 1 < p := by linarith only [hp.1]
  have hp0 : 0 < p := by linarith only [hp1]
  have hpden : 0 < p - 1 := sub_pos.mpr hp1
  let q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hpden
  by_cases hx : x = 0
  · subst x
    have hg : centeredEntropyGradient p (0 : Fin 3 → ℝ) = 0 := by
      ext i
      simp only [centeredEntropyGradient, Pi.zero_apply, zero_div, powerGradient_zero,
        mul_zero, zero_mul]
    rw [hg, lpNorm_zero hq0]
    linarith only [hp.1]
  obtain ⟨hr, hs⟩ := normalizedPowerMass_probability hp0 hx
  let r := normalizedPowerMass p x
  let v : Fin 3 → ℝ := fun i => _root_.HlawkaSchatten.powerGradient p (x i / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x) * entropyGradientScore p r i
  have hG : centeredEntropyGradient p x = p • v := by
    ext i
    simp only [centeredEntropyGradient, v, r, Pi.smul_apply, smul_eq_mul]
    ring
  have hpq : (p - 1) * q = p := by dsimp only [q]; field_simp [hpden.ne']
  have hpow (i : Fin 3) : |_root_.HlawkaSchatten.powerGradient p (x i / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x)| ^ q = r i := by
    rw [entropy_powerGradient_abs hp1, ← Real.rpow_mul (abs_nonneg _), hpq]
    rfl
  have hnorm : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm q v =
      (∑ i, r i * |entropyGradientScore p r i| ^ q) ^ ((p - 1) / p) := by
    have hqi : 1 / q = (p - 1) / p := by dsimp only [q]; field_simp [hpden.ne', hp0.ne']
    unfold _root_.HlawkaSchatten.DiagonalConstruction.lpNorm
    rw [hqi]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [v]
    rw [Real.norm_eq_abs, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hpow]
  have hLp : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm q v ≤ (33 / 50 : ℝ) * (46 / 33 : ℝ) ^ (2 / p) := by
    rw [hnorm]
    exact entropyGradientScore_Lq hp r hr hs
  rw [hG, lpNorm_smul hq0, abs_of_pos hp0]
  calc
    _ ≤ p * ((33 / 50 : ℝ) * (46 / 33 : ℝ) ^ (2 / p)) :=
      mul_le_mul_of_nonneg_left hLp hp0.le
    _ = (33 / 50 : ℝ) * p * (46 / 33 : ℝ) ^ (2 / p) := by ring
    _ ≤ (13 / 20 : ℝ) * p + 53 / 100 := entropyGradient_interpolationCoefficient hp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

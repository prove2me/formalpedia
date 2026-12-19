-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.largePairB_tangent
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T08:44:40.698457+00:00
-- url     : https://prove2.me/submissions/998762ea-583c-4bdb-b0d1-fef6276b16dd

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
/-- Concavity at one supplies the exact tangent bound on the complementary coordinate. -/
theorem solution {p T : ℝ} (hp : 1 ≤ p) (hT : 0 < T) (hT1 : T < 1) :
    largePairB p T ≤ 1 - T ^ p / p := by
  have hp0 : 0 < p := by linarith
  have hpow : T ^ p < 1 := Real.rpow_lt_one hT.le hT1 hp0
  have hrec : 1 / p ≤ (1 : ℝ) := (div_le_one hp0).2 hp
  have hh := rpow_one_add_le_one_add_mul_self
    (by linarith : -(1 : ℝ) ≤ -T ^ p) (one_div_nonneg.mpr hp0.le) hrec
  calc
    largePairB p T = (1 + -T ^ p) ^ (1 / p) := by simp only [largePairB, sub_eq_add_neg]
    _ ≤ 1 + (1 / p) * -T ^ p := hh
    _ = _ := by ring

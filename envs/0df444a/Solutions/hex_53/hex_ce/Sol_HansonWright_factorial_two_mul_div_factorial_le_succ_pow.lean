-- Prove2me | solution 1 for HansonWright.factorial_two_mul_div_factorial_le_succ_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:40:00.407145+00:00
-- url     : https://prove2.me/submissions/53582e4c-af1d-4175-9e47-4cf5697c6036

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution (m : ℕ) :
    (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) ≤
      ((2 * m + 1 : ℕ) : ℝ) ^ m := by
  have hnat : Nat.factorial (2 * m) ≤ (2 * m + 1) ^ m * Nat.factorial m := by
    calc Nat.factorial (2 * m)
        ≤ (2 * m) ^ m * Nat.factorial m := Nat.factorial_two_mul_le m
      _ ≤ (2 * m + 1) ^ m * Nat.factorial m := by
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) m)
  have hfac_pos : 0 < (Nat.factorial m : ℝ) := by positivity
  rw [div_le_iff₀ hfac_pos]
  exact_mod_cast hnat
end HansonWright

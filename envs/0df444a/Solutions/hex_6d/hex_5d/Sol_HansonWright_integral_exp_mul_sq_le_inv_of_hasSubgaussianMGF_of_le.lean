-- Prove2me | solution 1 for HansonWright.integral_exp_mul_sq_le_inv_of_hasSubgaussianMGF_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:07.359678+00:00
-- url     : https://prove2.me/submissions/299545ed-933c-46c3-ad7c-c9ae898afea4

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_cd.hex_14.Thm_HansonWright_integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le
import Theorems.hex_74.hex_d8.Thm_HansonWright_summable_integral_exp_sq_series_of_hasSubgaussianMGF_of_le
import Theorems.hex_ec.hex_25.Thm_HansonWright_integral_exp_mul_sq_eq_tsum_integrals
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ C0 : ℝ} (hθ : 0 ≤ θ)
    (hC0 : 0 < C0) (hc_le : (c : ℝ) ≤ C0)
    (hθ_small : θ * C0 * exp 1 < 1) :
    ∫ ω, exp (θ * X ω ^ 2) ∂μ ≤ exp 1 * (1 - θ * C0 * exp 1)⁻¹ := by
  set r : ℝ := θ * C0 * exp 1 with hr_def
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; positivity
  have hr_lt : r < 1 := by simpa [r, hr_def] using hθ_small
  have hsum :=
    summable_integral_exp_sq_series_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le hθ_small
  have hgeom : Summable fun m : ℕ => exp 1 * r ^ m :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left (exp 1)
  rw [integral_exp_mul_sq_eq_tsum_integrals h hθ hsum]
  calc
    (∑' m : ℕ, ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ)
        ≤ ∑' m : ℕ, exp 1 * r ^ m := by
          refine Summable.tsum_le_tsum ?_ hsum hgeom
          intro m
          simpa [r, hr_def] using
            integral_exp_sq_series_term_le_of_hasSubgaussianMGF_of_le h hθ hC0 hc_le m
    _ = exp 1 * (1 - r)⁻¹ := by
          rw [tsum_mul_left]
          rw [tsum_geometric_of_lt_one hr_nonneg hr_lt]
    _ = exp 1 * (1 - θ * C0 * exp 1)⁻¹ := by rw [hr_def]
end HansonWright

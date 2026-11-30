-- Prove2me | solution 1 for GaussianLSI.gaussian_logSobolev_CompSmo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:50:30.995006+00:00
-- url     : https://prove2.me/submissions/29f2a92e-2090-4699-8d03-c3bae2e97e17

import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
import Theorems.hex_c2.hex_89.Thm_BernoulliLSI_bernoulli_logSobolev_app
import Theorems.hex_f7.hex_dd.Thm_GaussianPoincare_tendsto_entropy_f_sq
import Theorems.hex_88.hex_cc.Thm_GaussianPoincare_tendsto_sum_sq_shifted_four_deriv_sq


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology
open scoped ENNReal Topology
open EfronSteinApp GaussianPoincare BernoulliLSI
open GaussianLSI
namespace GaussianLSI
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    LogSobolev.entropy stdGaussianMeasure (fun x => (f x)^2) ≤
    2 * ∫ x, (deriv f x)^2 ∂stdGaussianMeasure := by
  -- Step 1: Establish convergence of the LHS (entropy)
  have h_lhs : Tendsto (fun n => LogSobolev.entropy (rademacherLaw (n + 1)).toMeasure
      (fun x => (f x)^2)) atTop (𝓝 (LogSobolev.entropy stdGaussianMeasure (fun x => (f x)^2))) :=
    tendsto_entropy_f_sq hf
  -- Step 2: Establish convergence of the RHS (gradient sum → 4 * ∫ (deriv f)²)
  have h_sum : Tendsto (fun n => ∑ i : Fin (n + 1), ∫ x,
      (f (rademacherSumProd (n + 1) x) - f (rademacherSumShifted (n + 1) i x))^2
        ∂rademacherProductMeasure (n + 1)) atTop
      (𝓝 (4 * ∫ x, (deriv f x)^2 ∂stdGaussianMeasure)) :=
    tendsto_sum_sq_shifted_four_deriv_sq hf
  -- Step 3: The RHS of the discrete inequality converges to (1/2) * 4 * ∫ (deriv f)² = 2 * ∫ (deriv f)²
  have h_rhs : Tendsto (fun n => (1/2 : ℝ) * ∑ i : Fin (n + 1), ∫ x,
      (f (rademacherSumProd (n + 1) x) - f (rademacherSumShifted (n + 1) i x))^2
        ∂rademacherProductMeasure (n + 1)) atTop
      (𝓝 ((1/2 : ℝ) * (4 * ∫ x, (deriv f x)^2 ∂stdGaussianMeasure))) := by
    exact h_sum.const_mul (1/2 : ℝ)
  -- Simplify the limit: (1/2) * 4 = 2
  have h_rhs' : Tendsto (fun n => (1/2 : ℝ) * ∑ i : Fin (n + 1), ∫ x,
      (f (rademacherSumProd (n + 1) x) - f (rademacherSumShifted (n + 1) i x))^2
        ∂rademacherProductMeasure (n + 1)) atTop
      (𝓝 (2 * ∫ x, (deriv f x)^2 ∂stdGaussianMeasure)) := by
    convert h_rhs using 2
    ring
  -- Step 4: For each n, the Bernoulli log-Sobolev inequality holds
  have h_ineq : ∀ n : ℕ, LogSobolev.entropy (rademacherLaw (n + 1)).toMeasure (fun x => (f x)^2) ≤
      (1/2 : ℝ) * ∑ i : Fin (n + 1), ∫ x,
        (f (rademacherSumProd (n + 1) x) - f (rademacherSumShifted (n + 1) i x))^2
          ∂rademacherProductMeasure (n + 1) := fun n => bernoulli_logSobolev_app hf n
  -- Step 5: Pass the inequality to the limit
  exact le_of_tendsto_of_tendsto h_lhs h_rhs' (Eventually.of_forall h_ineq)
end GaussianLSI

-- Prove2me | solution 1 for ProbabilityTheory.hasLaw_eval_multivariateGaussian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:56:28.38177+00:00
-- url     : https://prove2.me/submissions/abae219f-3368-4884-8e98-23010ae07bd4

import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Theorems.hex_39.hex_43.Thm_EuclideanSpace_proj_apply
import Theorems.hex_0f.hex_b0.Thm_PiLp_coe_proj
open MeasureTheory ProbabilityTheory Filter Matrix NormedSpace WithLp
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder
open ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]
  {d : ℕ}
variable [BorelSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {hS : S.PosSemidef}
theorem solution (hS : S.PosSemidef) {i : ι} :
    HasLaw (fun x ↦ x i) (gaussianReal (μ i) (S i i).toNNReal) (multivariateGaussian μ S) := {
  aemeasurable := Measurable.aemeasurable (by fun_prop)
  map_eq := by
    rw [← EuclideanSpace.coe_proj ℝ, IsGaussian.map_eq_gaussianReal,
      ContinuousLinearMap.integral_comp_id_comm, integral_id_multivariateGaussian,
      EuclideanSpace.proj_apply, EuclideanSpace.coe_proj, variance_eval_multivariateGaussian hS]
    exact IsGaussian.integrable_id
}

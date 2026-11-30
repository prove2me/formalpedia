-- Prove2me | solution 1 for ProbabilityTheory.HasGaussianLaw.charFun_toLp_pi
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:56:49.278847+00:00
-- url     : https://prove2.me/submissions/88f8020c-d489-447f-b5b7-a8b3e18b1271

import Theorems.hex_33.hex_de.Thm_EuclideanSpace_real_inner_eq
import Theorems.hex_9e.hex_11.Thm_ProbabilityTheory_HasGaussianLaw_charFun_map_real
import Theorems.hex_29.hex_87.Thm_ProbabilityTheory_IsGaussian_covarianceBilin_apply
import Theorems.hex_8f.hex_fc.Thm_ProbabilityTheory_covMatrix_apply_BM8fd8dc52
import Theorems.hex_01.hex_f4.Thm_ProbabilityTheory_covMatrix_map
import Theorems.hex_5b.hex_6f.Thm_ProbabilityTheory_covMatrix_mulVec
import Theorems.hex_2b.hex_07.Thm_ProbabilityTheory_covarianceBilin_apply_prod
import Theorems.hex_30.hex_0c.Thm_ProbabilityTheory_covarianceBilin_eq_dotProduct_covMatrix_mulVec
import Theorems.hex_32.hex_c0.Thm_ProbabilityTheory_dotProduct_covMatrix_mulVec
import Theorems.hex_af.hex_fe.Thm_ProbabilityTheory_isSymm_covarianceBilin
import Theorems.hex_9a.hex_ba.Thm_ProbabilityTheory_posSemidef_covMatrix
import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction



open MeasureTheory ProbabilityTheory Finset WithLp Complex
open scoped NNReal

open ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}



variable [Fintype ι]

theorem solution {X : ι → Ω → ℝ} (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (ξ : EuclideanSpace ℝ ι) :
    charFun (P.map (fun ω ↦ toLp 2 (X · ω))) ξ =
      exp (∑ i, ξ i * P[X i] * I - ∑ i, ∑ j, (ξ i : ℂ) * ξ j * (cov[X i, X j; P] / 2)) := by
  have := hX.isProbabilityMeasure
  nth_rw 1 [(hX.toLp_pi 2).isGaussian_map.charFun_eq', covarianceBilin_apply_pi,
    EuclideanSpace.real_inner_eq]
  · simp_rw [ofReal_sum, Finset.sum_mul, ← mul_div_assoc, Finset.sum_div,
      integral_complex_ofReal, ← ofReal_mul]
    congrm exp (∑ i, Complex.ofReal (_ * ?_) * I - _)
    rw [integral_map, eval_integral_piLp]
    · simp
    · simp only [id_eq, PiLp.toLp_apply]
      exact fun i ↦ (hX.eval i).integrable
    · exact (measurable_toLp 2 _).comp_aemeasurable hX.aemeasurable
    · exact aestronglyMeasurable_id
  · exact fun i ↦ (hX.eval i).memLp_two

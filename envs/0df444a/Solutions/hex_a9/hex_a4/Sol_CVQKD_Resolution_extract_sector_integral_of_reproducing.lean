-- Prove2me | solution 1 for CVQKD.Resolution.extract_sector_integral_of_reproducing
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:26.269632+00:00
-- url     : https://prove2.me/submissions/0ddf1c96-13e9-4b7d-8095-817606237d54

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_85.hex_0a.Def_CVQKD_Resolution_AmplitudeAnalysis
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure
import Theorems.hex_46.hex_24.Thm_CVQKD_Resolution_circleAverage_determinant_kernel_coefficient
import Theorems.hex_2e.hex_34.Thm_CVQKD_Resolution_exists_bound_mixed_kernel_phase
import Theorems.hex_e1.hex_07.Thm_CVQKD_Resolution_matrixBall_phase_iff
import Theorems.hex_6c.hex_b2.Thm_CVQKD_Resolution_weightedMeasure_finite
import Mathlib.Topology.Order.Compact

noncomputable section

section
/- Finite Fourier extraction from an explicitly displayed functional identity.
FiniteResolution supplies that identity using the proved bounded holomorphic
reproducing theorem. These intermediate implications introduce no axioms. -/
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric Real
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem ae_mem_matrixBall_weighted (n : ℕ) :
    ∀ᵐ Z ∂weightedMeasure n, Z ∈ matrixBall := by
  apply (ae_withDensity_iff (continuous_weightedDensity n).measurable.ennreal_ofReal).2
  filter_upwards [ae_restrict_mem measurableSet_matrixBall] with Z hZ
  exact fun _ => hZ
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric Real
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n : ℕ) (hn : 4 ≤ n) (k l : ℕ)
    (f : ParameterMatrix → ℂ) (hfm : Measurable f)
    (hfi : Integrable f (weightedMeasure n))
    (hphase : ∀ z : ℂ, ∀ A : ParameterMatrix, f (z • A) = z ^ k * f A)
    (hrep : ∀ A ∈ matrixBall,
      (∫ Z, f Z * (1 - Z.conjTranspose * A).det⁻¹ ^ n ∂weightedMeasure n) = f A)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    (∫ Z, f Z * inner ℂ (coherentSector n l Z) (coherentSector n l A) ∂weightedMeasure n) =
      if k = l then f A else 0 := by
  let ν := weightedMeasure n
  have : IsFiniteMeasure ν := weightedMeasure_finite hn
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let F : ℝ → ParameterMatrix → ℂ := fun θ Z =>
    conj (circleMap 0 1 θ) ^ l * (f Z * (1 - Z.conjTranspose * (circleMap 0 1 θ • A)).det⁻¹ ^ n)
  have hz (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  obtain ⟨C, hC⟩ := exists_bound_mixed_kernel_phase n A hA
  have hF : Measurable (Function.uncurry F) := by
    dsimp [F]
    fun_prop
  have hmem : ∀ᵐ p : ℝ × ParameterMatrix ∂μ.prod ν, p.2 ∈ matrixBall :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_matrixBall)).2
      (Filter.Eventually.of_forall (fun _ => ae_mem_matrixBall_weighted n))
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply ((hfi.norm.const_mul C).comp_snd μ).mono' hF.aestronglyMeasurable
    filter_upwards [hmem] with p hp
    dsimp [Function.uncurry, F]
    simp only [norm_mul, norm_pow, Complex.norm_conj, norm_circleMap_zero, abs_one,
      one_pow, one_mul]
    simpa only [mul_comm C, norm_pow] using mul_le_mul_of_nonneg_left
      (hC p.2 hp _ (hz p.1)) (norm_nonneg (f p.2))
  have hswap := integral_integral_swap hi
  have hin (θ : ℝ) : (∫ Z, F θ Z ∂ν) =
      conj (circleMap 0 1 θ) ^ l * (circleMap 0 1 θ) ^ k * f A := by
    rw [show (∫ Z, F θ Z ∂ν) = conj (circleMap 0 1 θ) ^ l *
      (∫ Z, f Z * (1 - Z.conjTranspose * (circleMap 0 1 θ • A)).det⁻¹ ^ n ∂ν) by
        exact integral_const_mul _ _]
    rw [hrep _ ((matrixBall_phase_iff _ (hz θ) A).2 hA), hphase]
    ring
  have hfirst : (2 * Real.pi)⁻¹ • (∫ θ, ∫ Z, F θ Z ∂ν ∂μ) =
      if k = l then f A else 0 := by
    simp_rw [hin]
    have h := circleAverage_conj_pow_mul_pow l k
    have he : circleAverage (fun z : ℂ => conj z ^ l * z ^ k * f A) 0 1 =
        (circleAverage (fun z : ℂ => conj z ^ l * z ^ k) 0 1) * f A := by
      simp only [circleAverage_def, intervalIntegral.integral_mul_const, smul_mul_assoc]
    rw [h] at he
    simpa only [circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      μ, ite_mul, one_mul, zero_mul, eq_comm] using he
  have hsecond : (2 * Real.pi)⁻¹ • (∫ Z, ∫ θ, F θ Z ∂μ ∂ν) =
      ∫ Z, f Z * inner ℂ (coherentSector n l Z) (coherentSector n l A) ∂ν := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [ae_mem_matrixBall_weighted n] with Z hZ
    have he : (2 * Real.pi)⁻¹ • (∫ θ, F θ Z ∂μ) = f Z *
      circleAverage (fun z : ℂ => conj z ^ l * (1 - Z.conjTranspose * (z • A)).det⁻¹ ^ n) 0 1 := by
      rw [circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      dsimp only [μ, F]
      rw [mul_smul_comm, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun θ => by ring)
    rw [he, circleAverage_determinant_kernel_coefficient n (by omega) Z A hZ hA l]
  exact hsecond.symm.trans ((congrArg (fun x : ℂ => (2 * Real.pi)⁻¹ • x) hswap).symm.trans hfirst)

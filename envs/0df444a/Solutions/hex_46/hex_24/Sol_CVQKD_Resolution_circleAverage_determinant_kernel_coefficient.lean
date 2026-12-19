-- Prove2me | solution 1 for CVQKD.Resolution.circleAverage_determinant_kernel_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:31.886995+00:00
-- url     : https://prove2.me/submissions/9401ea34-9b3d-4ac7-84ac-b397ca59650e

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_43.hex_a5.Def_CVQKD_Fock_KernelSeries
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_18.hex_74.Def_CVQKD_Resolution_SectorSpan
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_57.hex_cf.Thm_CVQKD_Fock_summable_mixed_kernelCoeff
import Theorems.hex_8f.hex_59.Thm_CVQKD_Fock_unnormalizedCoherent_inner
import Theorems.hex_ef.hex_48.Thm_CVQKD_Fock_unnormalizedCoherent_inner_series
import Theorems.hex_e1.hex_07.Thm_CVQKD_Resolution_matrixBall_phase_iff

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric Real
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem circleAverage_powerSeries_coefficient (c : ℕ → ℂ) (hc : Summable (fun j => ‖c j‖))
    (l : ℕ) :
    circleAverage (fun z : ℂ => conj z ^ l * ∑' j, z ^ j * c j) 0 1 = c l := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let F : ℕ → ℝ → ℂ := fun j θ =>
    conj (circleMap 0 1 θ) ^ l * (circleMap 0 1 θ) ^ j * c j
  have hi (j : ℕ) : Integrable (F j) μ := by
    exact ((by fun_prop : Continuous (F j)).intervalIntegrable 0 (2 * Real.pi)).1
  have hn (j : ℕ) : (∫ θ, ‖F j θ‖ ∂μ) = (2 * Real.pi) * ‖c j‖ := by
    simp [F, μ, norm_pow, integral_const, Measure.real,
      Real.volume_Ioc, Real.pi_pos.le]
  have hs : Summable (fun j => ∫ θ, ‖F j θ‖ ∂μ) := by
    simp_rw [hn]
    exact hc.mul_left _
  have hterm (j : ℕ) : (2 * Real.pi)⁻¹ • (∫ θ, F j θ ∂μ) =
      if l = j then c j else 0 := by
    have h := circleAverage_conj_pow_mul_pow l j
    have he : circleAverage (fun z : ℂ => conj z ^ l * z ^ j * c j) 0 1 =
        (circleAverage (fun z : ℂ => conj z ^ l * z ^ j) 0 1) * c j := by
      simp only [circleAverage_def, intervalIntegral.integral_mul_const, smul_mul_assoc]
    rw [h] at he
    simpa only [circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      F, μ, ite_mul, one_mul, zero_mul] using he
  calc
    _ = (2 * Real.pi)⁻¹ • (∫ θ, ∑' j, F j θ ∂μ) := by
      rw [circleAverage_def, intervalIntegral.integral_of_le (by positivity)]
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun θ => by simp only [F, ← tsum_mul_left, mul_assoc])
    _ = (2 * Real.pi)⁻¹ • (∑' j, ∫ θ, F j θ ∂μ) :=
      congrArg _ (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = ∑' j, (2 * Real.pi)⁻¹ • (∫ θ, F j θ ∂μ) := (tsum_const_smul'' _).symm
    _ = c l := by simp_rw [hterm]; simp
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric Real
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (n : ℕ) (hn : 0 < n)
    (Z A : ParameterMatrix) (hZ : Z ∈ matrixBall) (hA : A ∈ matrixBall) (l : ℕ) :
    circleAverage (fun z : ℂ => conj z ^ l * (1 - Z.conjTranspose * (z • A)).det⁻¹ ^ n) 0 1 =
      inner ℂ (coherentSector n l Z) (coherentSector n l A) := by
  let c : ℕ → ℂ := fun j => inner ℂ (coherentSector n j Z) (coherentSector n j A)
  have hc : Summable (fun j => ‖c j‖) := by
    have hs := summable_mixed_kernelCoeff n hn Z A hZ hA
    convert hs.norm using 1
    funext j
    rw [show c j = inner ℂ (coherentSector n j Z) (coherentSector n j A) from rfl,
      coherentSector_inner_kernelCoeff]
  have he : circleAverage
      (fun z : ℂ => conj z ^ l * (1 - Z.conjTranspose * (z • A)).det⁻¹ ^ n) 0 1 =
      circleAverage (fun z : ℂ => conj z ^ l * ∑' j, z ^ j * c j) 0 1 := by
    apply circleAverage_congr_sphere
    intro z hz
    have hzn : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right, abs_one] using hz
    dsimp only
    rw [← unnormalizedCoherent_inner n hn Z (z • A) hZ ((matrixBall_phase_iff z hzn A).2 hA),
      unnormalizedCoherent_inner_series n hn Z (z • A) hZ ((matrixBall_phase_iff z hzn A).2 hA)]
    simp only [coherentSector_phase, inner_smul_right, c]
  rw [he]
  exact circleAverage_powerSeries_coefficient c hc l

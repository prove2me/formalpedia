-- Prove2me | solution 1 for DeGiorgi.divergenceRHSOfField_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:52:15.353154+00:00
-- url     : https://prove2.me/submissions/e66329fc-e81f-4525-943a-ea611eff9420

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_83.hex_2d.Thm_DeGiorgi_integrable_divergenceRHSIntegrandOfField
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_79.Thm_DeGiorgi_MemW1pWitness_weakGrad_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {F : E → E} (hF : MemLp F 2 (volume.restrict Ω))
    {v : E → ℝ} (hv : MemW1pWitness 2 v Ω) :
    |divergenceRHSOfField F hv| ≤
      (∫ x, ‖F x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) *
        (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by
  let μ : Measure E := volume.restrict Ω
  have hint_int := integrable_divergenceRHSIntegrandOfField hF hv
  have hpointwise :
      ∀ᵐ x ∂μ, ‖divergenceRHSIntegrandOfField F hv x‖ ≤ ‖F x‖ * ‖hv.weakGrad x‖ := by
    filter_upwards with x
    simpa [divergenceRHSIntegrandOfField] using abs_real_inner_le_norm (F x) (hv.weakGrad x)
  have hnorm_le :
      ∫ x, ‖divergenceRHSIntegrandOfField F hv x‖ ∂μ ≤
        ∫ x, ‖F x‖ * ‖hv.weakGrad x‖ ∂μ := by
    have hdom_int : Integrable (fun x => ‖F x‖ * ‖hv.weakGrad x‖) μ :=
      (hv.weakGrad_memLp.norm.integrable_mul hF.norm).congr
        (Filter.Eventually.of_forall fun x => mul_comm _ _)
    exact integral_mono_ae hint_int.norm hdom_int hpointwise
  have hF_memLp : MemLp F (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hF
  have hholder :
      ∫ x, ‖F x‖ * ‖hv.weakGrad x‖ ∂μ ≤
        (∫ x, ‖F x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    have hhv_memLp : MemLp hv.weakGrad (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa using hv.weakGrad_memLp
    exact
      integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := F) (g := hv.weakGrad)
        Real.HolderConjugate.two_two hF_memLp hhv_memLp
  simpa [divergenceRHSOfField, μ] using
    (calc
      |divergenceRHSOfField F hv| = ‖∫ x, divergenceRHSIntegrandOfField F hv x ∂μ‖ := by
        simp [divergenceRHSOfField, μ]
      _ ≤ ∫ x, ‖divergenceRHSIntegrandOfField F hv x‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖F x‖ * ‖hv.weakGrad x‖ ∂μ := hnorm_le
      _ ≤
        (∫ x, ‖F x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hholder)
end DeGiorgi

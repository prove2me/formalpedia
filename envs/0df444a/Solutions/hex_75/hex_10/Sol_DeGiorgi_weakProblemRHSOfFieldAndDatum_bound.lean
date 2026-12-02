-- Prove2me | solution 1 for DeGiorgi.weakProblemRHSOfFieldAndDatum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:53:27.545391+00:00
-- url     : https://prove2.me/submissions/ef7bf17c-c8fb-41cf-9911-d82ed0c96b5d

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_10.hex_0f.Thm_DeGiorgi_bilinForm_bound
import Theorems.hex_69.hex_bf.Thm_DeGiorgi_divergenceRHSOfField_bound
import Theorems.hex_3d.hex_3d.Thm_DeGiorgi_weakProblemRHSOfFieldAndDatum_eq_of_memH01
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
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
    {Ω : Set E} (hΩ : IsOpen Ω)
    (A : EllipticCoeff d Ω)
    {F : E → E} (hF : MemLp F 2 (volume.restrict Ω))
    {u₀ : E → ℝ} (hu₀ : MemW1pWitness 2 u₀ Ω)
    (v : E → ℝ) (hv0 : MemH01 v Ω) (hv : MemW1pWitness 2 v Ω) :
    |weakProblemRHSOfFieldAndDatum (A := A) (Ω := Ω) F hu₀ v| ≤
      ((∫ x, ‖F x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) +
          A.Λ * (∫ x, ‖hu₀.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ))) *
        (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by
  let CF : ℝ :=
    (∫ x, ‖F x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ))
  let CU : ℝ :=
    A.Λ * (∫ x, ‖hu₀.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ))
  let GV : ℝ :=
    (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ))
  rw [weakProblemRHSOfFieldAndDatum_eq_of_memH01 hΩ A hu₀ hv0 hv]
  have hdiv : |divergenceRHSOfField F hv| ≤ CF * GV := by
    simpa [CF, GV] using divergenceRHSOfField_bound hF hv
  have hbilin : |bilinFormOfCoeff A hu₀ hv| ≤ CU * GV := by
    simpa [CU, GV, mul_assoc] using bilinForm_bound A hu₀ hv
  calc
    |divergenceRHSOfField F hv - bilinFormOfCoeff A hu₀ hv|
      = |divergenceRHSOfField F hv + (-bilinFormOfCoeff A hu₀ hv)| := by ring_nf
    _ ≤ |divergenceRHSOfField F hv| + |-bilinFormOfCoeff A hu₀ hv| := abs_add_le _ _
    _ = |divergenceRHSOfField F hv| + |bilinFormOfCoeff A hu₀ hv| := by simp
    _ ≤ CF * GV + CU * GV := add_le_add hdiv hbilin
    _ = (CF + CU) * GV := by ring
    _ = ((∫ x, ‖F x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) +
          A.Λ * (∫ x, ‖hu₀.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ))) *
        (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by
      rfl
end DeGiorgi

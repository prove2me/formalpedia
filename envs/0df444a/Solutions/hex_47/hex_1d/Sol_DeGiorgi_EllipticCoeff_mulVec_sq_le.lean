-- Prove2me | solution 1 for DeGiorgi.EllipticCoeff.mulVec_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:39:52.79317+00:00
-- url     : https://prove2.me/submissions/71dff6f9-35a4-499d-82ed-793776e0aee4

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_9d.hex_82.Thm_P2M_DeGiorgi_EllipticCoeff___pos_6196f857ad02
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_16.hex_cf.Thm_DeGiorgi_EllipticCoeff_inv_matMulE_matMulE
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
open DeGiorgi.EllipticCoeff
variable {d : ℕ} [NeZero d] {Ω : Set (AmbientSpace d)} (A : EllipticCoeff d Ω)
namespace DeGiorgi.EllipticCoeff
theorem _root_.solution :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), ∀ ξ : AmbientSpace d,
      ‖matMulE (A.a x) ξ‖ ^ 2 ≤ A.Λ * ⟪ξ, matMulE (A.a x) ξ⟫_ℝ := by
  filter_upwards [A.coercive, A.coercive_inv] with x hx_coercive hx_inv
  intro ξ
  let η : AmbientSpace d := matMulE (A.a x) ξ
  have hscaled :
      ‖η‖ ^ 2 ≤ A.Λ * ⟪η, matMulE ((A.a x)⁻¹) η⟫_ℝ := by
    have h := mul_le_mul_of_nonneg_left (hx_inv η) A.Λ_nonneg
    have hΛ_ne : A.Λ ≠ 0 := ne_of_gt A.Λ_pos
    simpa [η, mul_assoc, hΛ_ne] using h
  calc
    ‖matMulE (A.a x) ξ‖ ^ 2 = ‖η‖ ^ 2 := by
      rfl
    _ ≤ A.Λ * ⟪η, matMulE ((A.a x)⁻¹) η⟫_ℝ := hscaled
    _ = A.Λ * ⟪η, ξ⟫_ℝ := by
      rw [A.inv_matMulE_matMulE hx_coercive ξ]
    _ = A.Λ * ⟪ξ, η⟫_ℝ := by
      rw [real_inner_comm]
    _ = A.Λ * ⟪ξ, matMulE (A.a x) ξ⟫_ℝ := by
      rfl
end DeGiorgi.EllipticCoeff

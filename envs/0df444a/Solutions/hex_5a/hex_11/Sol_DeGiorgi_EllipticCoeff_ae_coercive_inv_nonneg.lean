-- Prove2me | solution 1 for DeGiorgi.EllipticCoeff.ae_coercive_inv_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:38:43.748326+00:00
-- url     : https://prove2.me/submissions/7104915f-f44e-4fff-a04f-72155536aca0

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426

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
      0 ≤ ⟪ξ, matMulE ((A.a x)⁻¹) ξ⟫_ℝ := by
  filter_upwards [A.coercive_inv] with x hx
  intro ξ
  have hnonneg : 0 ≤ A.Λ⁻¹ * ‖ξ‖ ^ 2 := by
    exact mul_nonneg (inv_nonneg.mpr A.Λ_nonneg) (sq_nonneg ‖ξ‖)
  exact le_trans hnonneg (hx ξ)
end DeGiorgi.EllipticCoeff

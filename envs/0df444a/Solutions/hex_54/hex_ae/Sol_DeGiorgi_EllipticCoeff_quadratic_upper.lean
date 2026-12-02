-- Prove2me | solution 1 for DeGiorgi.EllipticCoeff.quadratic_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:40:50.44493+00:00
-- url     : https://prove2.me/submissions/7d316cb7-af1f-454f-bea5-c233ba89b11a

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_00.hex_46.Thm_DeGiorgi_EllipticCoeff_lam_nonneg
import Theorems.hex_f0.hex_72.Thm_P2M_DeGiorgi_EllipticCoeff___nonneg_8b14a882e426
import Theorems.hex_47.hex_1d.Thm_DeGiorgi_EllipticCoeff_mulVec_sq_le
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
      ⟪ξ, matMulE (A.a x) ξ⟫_ℝ ≤ A.Λ * ‖ξ‖ ^ 2 := by
  filter_upwards [A.coercive, A.mulVec_sq_le] with x hx_coercive hx_mul ξ
  let q : ℝ := ⟪ξ, matMulE (A.a x) ξ⟫_ℝ
  let m : ℝ := ‖matMulE (A.a x) ξ‖
  let n : ℝ := ‖ξ‖
  have hq_nonneg : 0 ≤ q := by
    exact le_trans (mul_nonneg A.lam_nonneg (sq_nonneg ‖ξ‖)) (by simpa [q] using hx_coercive ξ)
  have hq_le : q ≤ n * m := by
    simpa [q, m, n, abs_of_nonneg hq_nonneg, mul_comm] using
      (abs_real_inner_le_norm ξ (matMulE (A.a x) ξ))
  have hm_sq : m ^ 2 ≤ A.Λ * q := by
    simpa [m, q] using hx_mul ξ
  have hn_nonneg : 0 ≤ n := norm_nonneg ξ
  have hm_nonneg : 0 ≤ m := norm_nonneg (matMulE (A.a x) ξ)
  have hq_mul : q * q ≤ (A.Λ * n ^ 2) * q := by
    nlinarith [hq_le, hm_sq, hn_nonneg, hm_nonneg, A.Λ_nonneg]
  have hupper : q ≤ A.Λ * n ^ 2 := by
    by_cases hq_zero : q = 0
    · have hnonneg : 0 ≤ A.Λ * n ^ 2 := mul_nonneg A.Λ_nonneg (sq_nonneg n)
      simpa [hq_zero] using hnonneg
    · have hq_pos : 0 < q := lt_of_le_of_ne hq_nonneg (by simpa [eq_comm] using hq_zero)
      exact le_of_mul_le_mul_right
        (by simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hq_mul)
        hq_pos
  simpa [q, n] using hupper
end DeGiorgi.EllipticCoeff

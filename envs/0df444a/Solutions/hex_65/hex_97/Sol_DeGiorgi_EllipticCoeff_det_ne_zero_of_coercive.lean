-- Prove2me | solution 1 for DeGiorgi.EllipticCoeff.det_ne_zero_of_coercive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:37:53.993149+00:00
-- url     : https://prove2.me/submissions/7de4ec16-f6f5-4633-8fb2-2bea869c3b2c

import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_00.hex_46.Thm_DeGiorgi_EllipticCoeff_lam_nonneg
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
theorem _root_.solution {x : AmbientSpace d}
    (hx : ∀ ξ : AmbientSpace d,
      A.lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, matMulE (A.a x) ξ⟫_ℝ) :
    (A.a x).det ≠ 0 := by
  classical
  rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  intro hsing
  rcases hsing with ⟨v, hv_ne, hv_zero⟩
  let ξ : AmbientSpace d := WithLp.toLp 2 v
  have hξ_zero_action : matMulE (A.a x) ξ = 0 := by
    apply PiLp.ext
    intro i
    simp [matMulE, ξ, hv_zero]
  have hcoer : A.lam * ‖ξ‖ ^ 2 ≤ ⟪ξ, matMulE (A.a x) ξ⟫_ℝ := hx ξ
  have hmul_nonneg : 0 ≤ A.lam * ‖ξ‖ ^ 2 := by
    exact mul_nonneg A.lam_nonneg (sq_nonneg ‖ξ‖)
  have hmul_eq_zero : A.lam * ‖ξ‖ ^ 2 = 0 := by
    refine le_antisymm ?_ hmul_nonneg
    simpa [hξ_zero_action] using hcoer
  have hnorm_sq_eq_zero : ‖ξ‖ ^ 2 = 0 := by
    exact (mul_eq_zero.mp hmul_eq_zero).resolve_left (ne_of_gt A.hlam)
  have hnorm_eq_zero : ‖ξ‖ = 0 := by
    nlinarith [sq_nonneg ‖ξ‖, hnorm_sq_eq_zero]
  have hξ_zero' : ξ = 0 := norm_eq_zero.mp hnorm_eq_zero
  have hv_zero' : v = 0 := by
    have hcoords : ξ.ofLp = 0 := by
      simpa [ξ] using congrArg (fun η : AmbientSpace d => η.ofLp) hξ_zero'
    simpa [ξ] using hcoords
  exact hv_ne hv_zero'
end DeGiorgi.EllipticCoeff

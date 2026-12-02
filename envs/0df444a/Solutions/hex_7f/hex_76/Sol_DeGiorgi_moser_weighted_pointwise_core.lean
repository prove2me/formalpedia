-- Prove2me | solution 1 for DeGiorgi.moser_weighted_pointwise_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:20.288177+00:00
-- url     : https://prove2.me/submissions/398c5f2a-717e-4ca7-8061-5a9e83b6759e

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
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
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Λ η ζ ψ ψd Q M : ℝ}
    (hΛ : 0 < Λ) (hψd : 0 < ψd)
    (hcoeff : |M| ^ 2 ≤ Λ * Q) :
    2 * η * |ψ| * ζ * |M| ≤
      (1 / 2 : ℝ) * η ^ 2 * ψd * Q + 2 * Λ * ζ ^ 2 * (|ψ| ^ 2 / ψd) := by
  let a : ℝ := η * |M| * Real.sqrt ψd / Real.sqrt (2 * Λ)
  let b : ℝ := Real.sqrt (2 * Λ) * ζ * |ψ| / Real.sqrt ψd
  have hyoung : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  have hsqrtΛ_pos : 0 < Real.sqrt (2 * Λ) := by
    apply Real.sqrt_pos.2
    positivity
  have hsqrtΛ_ne : Real.sqrt (2 * Λ) ≠ 0 := hsqrtΛ_pos.ne'
  have hsqrtψd_pos : 0 < Real.sqrt ψd := Real.sqrt_pos.2 hψd
  have hsqrtψd_ne : Real.sqrt ψd ≠ 0 := hsqrtψd_pos.ne'
  have hsqrtΛ_sq : (Real.sqrt (2 * Λ)) ^ 2 = 2 * Λ := by
    rw [Real.sq_sqrt]
    positivity
  have hsqrtψd_sq : (Real.sqrt ψd) ^ 2 = ψd := by
    rw [Real.sq_sqrt hψd.le]
  have ha_sq :
      a ^ 2 = η ^ 2 * |M| ^ 2 * ψd / (2 * Λ) := by
    dsimp [a]
    rw [div_pow, mul_pow, mul_pow, hsqrtψd_sq, hsqrtΛ_sq]
  have hb_sq :
      b ^ 2 = 2 * Λ * ζ ^ 2 * (|ψ| ^ 2 / ψd) := by
    dsimp [b]
    rw [div_pow, mul_pow, mul_pow, hsqrtΛ_sq, hsqrtψd_sq]
    ring
  have hcoeff' :
      η ^ 2 * |M| ^ 2 * ψd / (2 * Λ) ≤ (1 / 2 : ℝ) * η ^ 2 * ψd * Q := by
    have hmul :
        (η ^ 2 * ψd / (2 * Λ)) * (|M| ^ 2) ≤
          (η ^ 2 * ψd / (2 * Λ)) * (Λ * Q) := by
      refine mul_le_mul_of_nonneg_left hcoeff ?_
      positivity
    have hfac :
        (η ^ 2 * ψd / (2 * Λ)) * (Λ * Q) =
          (1 / 2 : ℝ) * η ^ 2 * ψd * Q := by
      field_simp [hΛ.ne']
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul.trans_eq hfac
  have hmain :
      2 * η * |ψ| * ζ * |M| ≤
        η ^ 2 * |M| ^ 2 * ψd / (2 * Λ) + 2 * Λ * ζ ^ 2 * (|ψ| ^ 2 / ψd) := by
    have hconv : 2 * a * b = 2 * η * |ψ| * ζ * |M| := by
      dsimp [a, b]
      field_simp [hsqrtΛ_ne, hsqrtψd_ne]
    rwa [hconv, ha_sq, hb_sq] at hyoung
  have hsum :
      η ^ 2 * |M| ^ 2 * ψd / (2 * Λ) + 2 * Λ * ζ ^ 2 * (|ψ| ^ 2 / ψd) ≤
        (1 / 2 : ℝ) * η ^ 2 * ψd * Q + 2 * Λ * ζ ^ 2 * (|ψ| ^ 2 / ψd) := by
    nlinarith [hcoeff']
  exact hmain.trans hsum
end DeGiorgi

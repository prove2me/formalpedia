-- Prove2me | solution 1 for DeGiorgi.moserDyadicRadius_antitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:02:23.388285+00:00
-- url     : https://prove2.me/submissions/f7a5a92a-2e2a-42fa-a513-e3a5dff30f72

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_58.hex_d7.Thm_DeGiorgi_moserDyadicRadius_eq_half_pow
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
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution
    {m n : ℕ} (hmn : m ≤ n) :
    moserDyadicRadius n ≤ moserDyadicRadius m := by
  rw [moserDyadicRadius_eq_half_pow, moserDyadicRadius_eq_half_pow]
  have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := by
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmn
  have hm_pos : 0 < (2 : ℝ) ^ m := by positivity
  have hn_pos : 0 < (2 : ℝ) ^ n := by positivity
  have hinv : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ := by
    exact (inv_le_inv₀ hn_pos hm_pos).2 hpow
  have hquarter_nonneg : 0 ≤ (1 / 4 : ℝ) := by norm_num
  exact mul_le_mul_of_nonneg_left (by simpa [one_div, inv_pow] using hinv) hquarter_nonneg
end DeGiorgi

-- Prove2me | solution 1 for DeGiorgi.moserRepresentative_large_distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:11:25.878272+00:00
-- url     : https://prove2.me/submissions/487968f4-a2f2-417e-bb6b-d3b0eeb05533

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Theorems.hex_b9.hex_db.Thm_DeGiorgi_pointwise_abs_le_moserRepresentative_on_halfBall
import Theorems.hex_26.hex_ff.Thm_DeGiorgi_C_harnack_le_C_holder_Moser
import Theorems.hex_29.hex_a3.Thm_DeGiorgi_C_harnack_nonneg
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_4d.hex_70.Thm_DeGiorgi_moserDecayAlpha_le_one
import Theorems.hex_a8.hex_36.Thm_DeGiorgi_moserHolderNorm_nonneg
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
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {x y : E}
    (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    (hy : y ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    (_hxy_ne : x ≠ y)
    (hlarge : (1 / 8 : ℝ) ≤ ‖x - y‖) :
    |moserRepresentative u x - moserRepresentative u y| ≤
      C_holder_Moser d * moserHolderNorm A u p₀ * ‖x - y‖ ^ moserDecayAlpha A := by
  let α : ℝ := moserDecayAlpha A
  let N : ℝ := moserHolderNorm A u p₀
  have hα_le : α ≤ 1 := by
    simpa [α] using moserDecayAlpha_le_one (d := d) hd A
  have hN_nonneg : 0 ≤ N := by
    simpa [N] using moserHolderNorm_nonneg (d := d) A hp₀
  have hC_nonneg : 0 ≤ C_holder_Moser d := by
    exact le_trans (C_harnack_nonneg (d := d) hd) (C_harnack_le_C_holder_Moser (d := d))
  have hx_abs :
      |moserRepresentative u x| ≤ (C_holder_Moser d / 64) * N := by
    simpa [N] using
      (pointwise_abs_le_moserRepresentative_on_halfBall
        (d := d) hd A hp₀ hsol hInt hx)
  have hy_abs :
      |moserRepresentative u y| ≤ (C_holder_Moser d / 64) * N := by
    simpa [N] using
      (pointwise_abs_le_moserRepresentative_on_halfBall
        (d := d) hd A hp₀ hsol hInt hy)
  have htri : |moserRepresentative u x - moserRepresentative u y|
      ≤ |moserRepresentative u x| + |moserRepresentative u y| := by
    simpa [sub_eq_add_neg, abs_neg] using
      abs_add_le (moserRepresentative u x) (-moserRepresentative u y)
  have hdist_nonneg : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hdist_le_one : ‖x - y‖ ≤ 1 := by
    have hx0 : dist x (0 : E) < 1 / 2 := by simpa using hx
    have hy0 : dist y (0 : E) < 1 / 2 := by simpa using hy
    have hdist_lt : dist x y < 1 := by
      calc
        dist x y ≤ dist x (0 : E) + dist y (0 : E) := by
          simpa [dist_comm] using (dist_triangle x (0 : E) y)
        _ < 1 / 2 + 1 / 2 := by linarith
        _ = 1 := by norm_num
    simpa [dist_eq_norm] using le_of_lt hdist_lt
  have hpow_lower : (1 / 8 : ℝ) ≤ ‖x - y‖ ^ α := by
    have hself :
        ‖x - y‖ ≤ ‖x - y‖ ^ α :=
      Real.self_le_rpow_of_le_one hdist_nonneg hdist_le_one hα_le
    linarith
  have hsum :
      |moserRepresentative u x| + |moserRepresentative u y| ≤
        (C_holder_Moser d / 32) * N := by
    nlinarith
  have hbig :
      (C_holder_Moser d / 32) * N ≤
        C_holder_Moser d * N * ‖x - y‖ ^ α := by
    have hone32 : (1 / 32 : ℝ) ≤ ‖x - y‖ ^ α := by
      linarith [hpow_lower]
    have hCN_nonneg : 0 ≤ C_holder_Moser d * N := mul_nonneg hC_nonneg hN_nonneg
    have hscaled := mul_le_mul_of_nonneg_left hone32 hCN_nonneg
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaled
  have hfinal :
      |moserRepresentative u x - moserRepresentative u y|
        ≤ C_holder_Moser d * N * ‖x - y‖ ^ α := by
    exact le_trans htri (le_trans hsum hbig)
  simpa [N, α] using hfinal
end DeGiorgi

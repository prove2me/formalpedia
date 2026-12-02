-- Prove2me | solution 1 for DeGiorgi.pointwise_abs_le_moserRepresentative_on_halfBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:10:18.067395+00:00
-- url     : https://prove2.me/submissions/99ad687c-8580-4c76-9997-d7f5451c4a26

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Theorems.hex_01.hex_87.Thm_DeGiorgi_moserRepresentative_mem_essInterval_on_smallBall
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_7a.hex_b4.Thm_DeGiorgi_ae_abs_le_moserHolderNorm_on_quarterBall
import Theorems.hex_b3.hex_4d.Thm_DeGiorgi_ae_lower_of_ae_abs_le
import Theorems.hex_41.hex_9e.Thm_DeGiorgi_ae_upper_of_ae_abs_le
import Theorems.hex_cd.hex_7a.Thm_DeGiorgi_essSup_le_of_ae_bdd
import Theorems.hex_02.hex_3e.Thm_DeGiorgi_le_essInf_of_ae_bdd
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_be.hex_19.Thm_DeGiorgi_restrict_ball_ne_zero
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
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ)) :
    |moserRepresentative u x| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by
  have hx_int :
      moserDyadicEssInf u x 0 ≤ dyadicBallAverageLimit u x (1 / 4 : ℝ) ∧
        dyadicBallAverageLimit u x (1 / 4 : ℝ) ≤ moserDyadicEssSup u x 0 := by
    simpa [moserDyadicEssInf, moserDyadicEssSup, ballMeasure, moserDyadicRadius] using
      (moserRepresentative_mem_essInterval_on_smallBall
        (d := d) hd A hp₀ hsol hInt hx
        (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num) hx
        (Metric.mem_ball_self (by norm_num : 0 < (1 / 4 : ℝ))))
  have hae :
      ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
        |u z| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ :=
    ae_abs_le_moserHolderNorm_on_quarterBall
      (d := d) hd A hp₀ hsol hInt hx
  have hupper :
      ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
        u z ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ :=
    ae_upper_of_ae_abs_le hae
  have hlower :
      ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
        -((C_holder_Moser d / 64) * moserHolderNorm A u p₀) ≤ u z :=
    ae_lower_of_ae_abs_le hae
  have hsup :
      moserDyadicEssSup u x 0 ≤
        (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by
    simpa [moserDyadicEssSup, ballMeasure, moserDyadicRadius] using
      (essSup_le_of_ae_bdd
        (μ := ballMeasure x (1 / 4 : ℝ))
        (restrict_ball_ne_zero (c := x) (r := (1 / 4 : ℝ)) (by norm_num))
        hlower hupper)
  have hinf :
      -((C_holder_Moser d / 64) * moserHolderNorm A u p₀) ≤ moserDyadicEssInf u x 0 := by
    simpa [moserDyadicEssInf, ballMeasure, moserDyadicRadius] using
      (le_essInf_of_ae_bdd
        (μ := ballMeasure x (1 / 4 : ℝ))
        (restrict_ball_ne_zero (c := x) (r := (1 / 4 : ℝ)) (by norm_num))
        hlower hupper)
  rcases hx_int with ⟨hx_lo, hx_hi⟩
  have hle :
      moserRepresentative u x ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by
    have hvx : moserRepresentative u x = dyadicBallAverageLimit u x (1 / 4 : ℝ) := by
      unfold moserRepresentative
      rw [if_pos hx]
    rw [hvx]
    exact le_trans hx_hi hsup
  have hge :
      -((C_holder_Moser d / 64) * moserHolderNorm A u p₀) ≤ moserRepresentative u x := by
    have hvx : moserRepresentative u x = dyadicBallAverageLimit u x (1 / 4 : ℝ) := by
      unfold moserRepresentative
      rw [if_pos hx]
    rw [hvx]
    exact le_trans hinf hx_lo
  exact abs_le.mpr ⟨hge, hle⟩
end DeGiorgi

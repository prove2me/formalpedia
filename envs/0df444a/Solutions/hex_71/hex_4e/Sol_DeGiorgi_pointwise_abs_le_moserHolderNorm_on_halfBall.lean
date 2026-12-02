-- Prove2me | solution 1 for DeGiorgi.pointwise_abs_le_moserHolderNorm_on_halfBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:01:08.250674+00:00
-- url     : https://prove2.me/submissions/233fe9f7-fdd3-4b71-a22f-2e068c855c85

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_f4.hex_2d.Thm_DeGiorgi_pointwise_le_of_ae_le_on_ball_inter_half
import Theorems.hex_71.hex_46.Thm_DeGiorgi_pointwise_ge_of_ae_ge_on_ball_inter_half
import Theorems.hex_7a.hex_b4.Thm_DeGiorgi_ae_abs_le_moserHolderNorm_on_quarterBall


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
    {u v : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    (hvu : v =ᵐ[μ1] u)
    (hv_cont : ContinuousOn v (Metric.ball (0 : E) (1 / 2 : ℝ)))
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ)) :
    |v x| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by
  have hae :
      ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
        |u z| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ :=
    ae_abs_le_moserHolderNorm_on_quarterBall
      (d := d) hd A hp₀ hsol hInt hx
  have hupper :
      ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
        u z ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by
    filter_upwards [hae] with z hz
    exact (abs_le.mp hz).2
  have hlower :
      ∀ᵐ z ∂ ballMeasure x (1 / 4 : ℝ),
        -((C_holder_Moser d / 64) * moserHolderNorm A u p₀) ≤ u z := by
    filter_upwards [hae] with z hz
    exact (abs_le.mp hz).1
  have hx_ball : x ∈ Metric.ball x (1 / 4 : ℝ) := Metric.mem_ball_self (by norm_num)
  have hle :
      v x ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ :=
    pointwise_le_of_ae_le_on_ball_inter_half
      (x := x) (c := x) (r := (1 / 4 : ℝ))
      (M := (C_holder_Moser d / 64) * moserHolderNorm A u p₀)
      hx hx_ball hv_cont hvu hupper
  have hge :
      -((C_holder_Moser d / 64) * moserHolderNorm A u p₀) ≤ v x :=
    pointwise_ge_of_ae_ge_on_ball_inter_half
      (x := x) (c := x) (r := (1 / 4 : ℝ))
      (m := -((C_holder_Moser d / 64) * moserHolderNorm A u p₀))
      hx hx_ball hv_cont hvu hlower
  exact abs_le.mpr ⟨hge, hle⟩
end DeGiorgi

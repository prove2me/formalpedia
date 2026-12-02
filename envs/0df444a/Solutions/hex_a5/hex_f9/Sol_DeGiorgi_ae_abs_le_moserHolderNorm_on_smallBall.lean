-- Prove2me | solution 1 for DeGiorgi.ae_abs_le_moserHolderNorm_on_smallBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:57.31542+00:00
-- url     : https://prove2.me/submissions/0521d59b-8f35-48b5-b2ba-a4f59827cb1b

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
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
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {c : E} (hc : c ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    {r : ℝ} (_hr : 0 < r) (hrq : r ≤ (1 / 4 : ℝ)) :
    ∀ᵐ z ∂ ballMeasure c r,
      |u z| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by
  have hquarter :
      ∀ᵐ z ∂ ballMeasure c (1 / 4 : ℝ),
        |u z| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ :=
    ae_abs_le_moserHolderNorm_on_quarterBall
      (d := d) hd A hp₀ hsol hInt hc
  have hsub : Metric.ball c r ⊆ Metric.ball c (1 / 4 : ℝ) := by
    exact Metric.ball_subset_ball hrq
  exact ae_restrict_of_ae_restrict_of_subset hsub hquarter
end DeGiorgi

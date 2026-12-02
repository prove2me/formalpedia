-- Prove2me | solution 1 for DeGiorgi.ae_neg_upper_of_ae_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:25.639242+00:00
-- url     : https://prove2.me/submissions/7e48595a-baf5-42fa-a996-102ac45da4c5

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution {μ : Measure E} {u : E → ℝ} {K : ℝ}
    (hu_lower : ∀ᵐ z ∂ μ, -K ≤ u z) :
    ∀ᵐ z ∂ μ, -u z ≤ K := by
  filter_upwards [hu_lower] with z hz
  linarith
end DeGiorgi

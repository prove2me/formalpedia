-- Prove2me | solution 2 for DeGiorgi.moserDecayAlpha_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:02:40.635582+00:00
-- url     : https://prove2.me/submissions/b494726e-38d6-4489-9cf4-f338f895ae98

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
theorem solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    0 < moserDecayAlpha A := by 
  first | positivity | exact Real.exp_pos _ | exact Real.pi_pos

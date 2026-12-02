-- Prove2me | solution 1 for DeGiorgi.JNBall.measurableSet_fivefold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:18:01.111243+00:00
-- url     : https://prove2.me/submissions/4eeeee6f-9dfb-4a28-82e3-00a914ef5c80

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.JNBall
namespace DeGiorgi.JNBall
theorem _root_.solution {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    MeasurableSet b.fivefold := measurableSet_ball
end DeGiorgi.JNBall

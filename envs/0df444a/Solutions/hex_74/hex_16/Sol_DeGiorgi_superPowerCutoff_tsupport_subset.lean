-- Prove2me | solution 1 for DeGiorgi.superPowerCutoff_tsupport_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:12:56.844832+00:00
-- url     : https://prove2.me/submissions/333306f4-597a-4143-828c-4a8601e90a57

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {p s : ℝ}
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    tsupport (superPowerCutoff (d := d) η u p) ⊆ Metric.ball (0 : E) s :=
  (tsupport_mul_subset_left
    (f := η) (g := fun x => |(u x)⁻¹| ^ (p / 2))).trans hη_sub_ball
end DeGiorgi

-- Prove2me | solution 1 for DeGiorgi.superPowerCutoffFwd_tsupport_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:16:38.862017+00:00
-- url     : https://prove2.me/submissions/3ed58950-05b8-499d-81c5-7c753c4a58be

import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics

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
    tsupport (superPowerCutoffFwd (d := d) η u p) ⊆ Metric.ball (0 : E) s :=
  (tsupport_mul_subset_left
    (f := η) (g := fun x => |u x| ^ (p / 2))).trans hη_sub_ball
end DeGiorgi

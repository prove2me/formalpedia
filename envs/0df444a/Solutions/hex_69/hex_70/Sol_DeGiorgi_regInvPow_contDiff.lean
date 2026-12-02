-- Prove2me | solution 1 for DeGiorgi.regInvPow_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:16:59.872478+00:00
-- url     : https://prove2.me/submissions/f4c19fe4-5365-4afc-9993-69ec41bf3932

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution {ε p : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (regInvPow ε p) := by
  unfold regInvPow
  apply ContDiff.sub
  · apply ContDiff.rpow
    · exact (contDiff_id.pow 2 |>.add contDiff_const).sqrt (fun t => by positivity)
    · exact contDiff_const
    · intro t
      exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  · exact contDiff_const
end DeGiorgi

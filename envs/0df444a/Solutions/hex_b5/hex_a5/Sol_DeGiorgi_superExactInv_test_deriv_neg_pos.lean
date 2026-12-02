-- Prove2me | solution 1 for DeGiorgi.superExactInv_test_deriv_neg_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:08:58.768162+00:00
-- url     : https://prove2.me/submissions/de141378-bd9b-405b-b8e2-a5212d322149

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
namespace DeGiorgi
theorem _root_.solution
    {ε p t : ℝ} (hε : 0 < ε) (hp : 0 < p) (ht : 0 < t) :
    0 < -(deriv (superExactShiftReg ε (-(1 + p))) t) := by
  rw [superExactShiftReg_deriv_eq_shifted (ε := ε) (a := -(1 + p)) hε ht]
  have hp1 : 0 < 1 + p := by linarith
  have hbase_pos : 0 < ε + t := by linarith
  have hpos : 0 < (1 + p) * (ε + t) ^ (-(1 + p) - 1) := by
    exact mul_pos hp1 (Real.rpow_pos_of_pos hbase_pos _)
  nlinarith
end DeGiorgi

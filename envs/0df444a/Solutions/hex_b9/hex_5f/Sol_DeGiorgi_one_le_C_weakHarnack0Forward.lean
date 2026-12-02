-- Prove2me | solution 1 for DeGiorgi.one_le_C_weakHarnack0Forward
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:10:19.502508+00:00
-- url     : https://prove2.me/submissions/1d8e4c48-0ca9-4d89-942f-f063c151cef5

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_81.hex_b1.Thm_DeGiorgi_moserChi_pos
import Theorems.hex_ce.hex_82.Thm_DeGiorgi_one_le_C_weakHarnack0


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 < (d : ℝ)) :
    1 ≤ C_weakHarnack0Forward (d := d) hd := by
  unfold C_weakHarnack0Forward
  have hbase : 1 ≤
      C_weakHarnack0 d * (volume.real (Metric.ball (0 : E) 1) + 1) := by
    have hC : 1 ≤ C_weakHarnack0 d := one_le_C_weakHarnack0 (d := d)
    have hV : 1 ≤ volume.real (Metric.ball (0 : E) 1) + 1 := by
      have hV_nonneg : 0 ≤ volume.real (Metric.ball (0 : E) 1) := by
        exact measureReal_nonneg
      linarith
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C_weakHarnack0 d * (volume.real (Metric.ball (0 : E) 1) + 1) := by
          exact mul_le_mul hC hV (by positivity) (by positivity)
  exact Real.one_le_rpow hbase (moserChi_pos (d := d) hd).le
end DeGiorgi

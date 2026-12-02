-- Prove2me | solution 1 for DeGiorgi.one_le_localMoserPrefactor_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:52:38.047162+00:00
-- url     : https://prove2.me/submissions/ca740fc4-9086-4317-927b-fc0044731f0a

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Theorems.hex_ff.hex_e5.Thm_DeGiorgi_one_le_C_Moser


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
namespace DeGiorgi
theorem _root_.solution :
    1 ≤ C_Moser d * (2 : ℝ) ^ (d : ℝ) := by
  have hpow : 1 ≤ (2 : ℝ) ^ (d : ℝ) := by
    exact Real.one_le_rpow (by norm_num) (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_C_Moser (d := d)) hpow
end DeGiorgi

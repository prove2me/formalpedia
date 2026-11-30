-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.area_pos_of_contains_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:08:33.513945+00:00
-- url     : https://prove2.me/submissions/73c39d80-e716-4999-a914-1f10d3fcb0ef

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Theorems.hex_95.hex_ab.Thm_NRR_Geometry_ConvexBody_area_lt_top

set_option autoImplicit true
open MeasureTheory
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open MeasureTheory
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody Plane) {x : Plane} {r : ℝ}
    (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ (K : Set Plane)) :
    0 < K.area := by
  have hball_pos : 0 < volume (Metric.closedBall x r) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume x hr)
      (measure_mono Metric.ball_subset_closedBall)
  have hpos : 0 < volume (K : Set Plane) :=
    lt_of_lt_of_le hball_pos (measure_mono hball)
  exact ENNReal.toReal_pos hpos.ne' K.area_lt_top.ne
end NRR.Geometry.ConvexBody

-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.exists_ball_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:05:34.923234+00:00
-- url     : https://prove2.me/submissions/6ca25a8e-3dce-4159-b9fa-80e0712749a3

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    ∃ x : E, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ (K : Set E) := by
  obtain ⟨x, hx⟩ := K.exists_interior_point
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨r, hr, hsub⟩ := hx
  exact ⟨x, r, hr, hsub⟩
end NRR.Geometry.ConvexBody

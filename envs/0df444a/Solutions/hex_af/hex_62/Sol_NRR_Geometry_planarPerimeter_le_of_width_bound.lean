-- Prove2me | solution 1 for NRR.Geometry.planarPerimeter_le_of_width_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:30.282277+00:00
-- url     : https://prove2.me/submissions/b9e5cf12-c778-4063-8496-8240a3cb0a47

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
import Theorems.hex_a0.hex_53.Thm_NRR_Geometry_intervalIntegrable_planarPerimeter_integrand


set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody
namespace NRR.Geometry
theorem _root_.solution
    (K : ConvexBody Plane) {C : ℝ}
    (hC : ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      widthFunction K (circleVec θ) ≤ C) :
    planarPerimeter K ≤ (Real.pi) * C := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on ?_ ?_ ?_ hC) (by positivity)) ?_ <;> norm_num
  · positivity
  · exact intervalIntegrable_planarPerimeter_integrand K
  · linarith
end NRR.Geometry

-- Prove2me | solution 1 for NRR.Geometry.planarPerimeter_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:55:41.525702+00:00
-- url     : https://prove2.me/submissions/28b6a625-096a-4865-9bae-e5eaad1cd301

import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter

set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody
namespace NRR.Geometry
theorem _root_.solution
    (K : ConvexBody Plane) :
    planarPerimeter K =
      (1 / 2 : ℝ) * ∫ θ in 0..(2 * Real.pi),
        widthFunction K (circleVec θ) :=
  rfl
end NRR.Geometry

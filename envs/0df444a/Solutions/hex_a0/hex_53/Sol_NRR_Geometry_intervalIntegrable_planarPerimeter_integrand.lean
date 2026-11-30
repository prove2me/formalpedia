-- Prove2me | solution 1 for NRR.Geometry.intervalIntegrable_planarPerimeter_integrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:12:56.042031+00:00
-- url     : https://prove2.me/submissions/637d1c3f-259d-4a1e-a825-fb66906a4c9b

import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Theorems.hex_73.hex_7b.Thm_NRR_Geometry_continuous_planarPerimeter_integrand

set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody
namespace NRR.Geometry
theorem _root_.solution
    (K : ConvexBody Plane) :
    IntervalIntegrable
      (fun θ : ℝ => widthFunction K (circleVec θ))
      volume 0 (2 * Real.pi) :=
  (continuous_planarPerimeter_integrand K).intervalIntegrable 0 (2 * Real.pi)
end NRR.Geometry

-- Prove2me | solution 1 for NRR.Geometry.planarPerimeter_ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:25.168324+00:00
-- url     : https://prove2.me/submissions/cd6fca55-8d45-4a67-be00-00e7c53d0d02

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_14.hex_56.Thm_NRR_Geometry_planarPerimeter_congr
attribute [local ext] NRR.Geometry.ConvexBody.ext



set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody
namespace NRR.Geometry
theorem _root_.solution
    {K L : ConvexBody Plane}
    (h : ∀ x, x ∈ (K : Set Plane) ↔ x ∈ (L : Set Plane)) :
    planarPerimeter K = planarPerimeter L := by
  apply planarPerimeter_congr
  exact Set.ext h
end NRR.Geometry

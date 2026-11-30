-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.area_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:58:34.676595+00:00
-- url     : https://prove2.me/submissions/119d41c5-402c-4e72-a872-c842c5a79a3b

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact


set_option autoImplicit true
open MeasureTheory
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open MeasureTheory
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody Plane) : volume (K : Set Plane) < ⊤ :=
  K.isCompact.measure_lt_top
end NRR.Geometry.ConvexBody

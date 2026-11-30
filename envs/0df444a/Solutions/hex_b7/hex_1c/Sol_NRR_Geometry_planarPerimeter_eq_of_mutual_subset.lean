-- Prove2me | solution 1 for NRR.Geometry.planarPerimeter_eq_of_mutual_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:10:33.413586+00:00
-- url     : https://prove2.me/submissions/aa325746-2b29-4c78-ab42-3d241402c10b

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Theorems.hex_f8.hex_ff.Thm_NRR_Geometry_planarPerimeter_mono

set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody
namespace NRR.Geometry
theorem _root_.solution
    {K L : ConvexBody Plane}
    (hKL : (K : Set Plane) ⊆ (L : Set Plane))
    (hLK : (L : Set Plane) ⊆ (K : Set Plane)) :
    planarPerimeter K = planarPerimeter L :=
  le_antisymm (planarPerimeter_mono hKL) (planarPerimeter_mono hLK)
end NRR.Geometry

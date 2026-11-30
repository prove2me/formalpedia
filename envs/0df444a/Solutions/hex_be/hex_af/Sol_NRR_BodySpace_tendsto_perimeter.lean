-- Prove2me | solution 1 for NRR.BodySpace.tendsto_perimeter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:44.406847+00:00
-- url     : https://prove2.me/submissions/b76679a3-528f-488c-840f-d582eb9e8f5a

import Mathlib
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
import Definitions.hex_ee.hex_83.Def_NRR_BodySpace_PerimeterContinuity
import Theorems.hex_f6.hex_6d.Thm_NRR_BodySpace_continuous_perimeter

set_option autoImplicit true
open Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.BodySpace
theorem _root_.solution
    (hA : 0 < A)
    {α : Type*} {l : Filter α}
    {C : α → BodySpace K A} {C₀ : BodySpace K A}
    (hC : Tendsto C l (𝓝 C₀)) :
    Tendsto
      (fun a => ((C a).toGeometryConvexBody hA).perimeter)
      l
      (𝓝 ((C₀.toGeometryConvexBody hA).perimeter)) :=
  ((continuous_perimeter hA).tendsto C₀).comp hC
end NRR.BodySpace

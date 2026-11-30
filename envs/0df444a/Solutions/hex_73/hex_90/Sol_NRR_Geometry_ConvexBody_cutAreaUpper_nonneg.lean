-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.cutAreaUpper_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:31:54.17061+00:00
-- url     : https://prove2.me/submissions/5e764d46-7393-4f0c-9f9a-83e37905ab72

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea

set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody Plane) (u : Plane) (c : ℝ) :
    0 ≤ cutAreaUpper K u c :=
  ENNReal.toReal_nonneg
end NRR.Geometry.ConvexBody

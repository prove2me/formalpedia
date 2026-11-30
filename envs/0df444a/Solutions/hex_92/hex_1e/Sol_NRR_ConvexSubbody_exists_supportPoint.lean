-- Prove2me | solution 1 for NRR.ConvexSubbody.exists_supportPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:46:45.207789+00:00
-- url     : https://prove2.me/submissions/ea5915fc-cb15-4e8e-9ef4-b0c05a148f7a

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_78.hex_cc.Thm_NRR_ConvexSubbody_inner_image_bddAbove
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_7b.hex_39.Thm_NRR_ConvexSubbody_nonempty
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty


set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) (u : Plane) :
    ∃ x ∈ (C.body : Set Plane), C.supportFunction u = (inner ℝ x u : ℝ) := by
  obtain ⟨x, hx, hmax⟩ :=
    C.isCompact.exists_isMaxOn C.nonempty (f := fun x : Plane => (inner ℝ x u : ℝ)) (by fun_prop)
  refine ⟨x, hx, ?_⟩
  apply le_antisymm
  · refine csSup_le ⟨(inner ℝ x u : ℝ), x, hx, rfl⟩ ?_
    rintro b ⟨y, hy, rfl⟩
    exact hmax hy
  · exact le_csSup (C.inner_image_bddAbove u) ⟨x, hx, rfl⟩
end NRR.ConvexSubbody

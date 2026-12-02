-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphVertexStar_preimage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:07:32.721716+00:00
-- url     : https://prove2.me/submissions/55f68627-7f9a-470f-a80a-cb4d5cb06984

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Theorems.hex_7e.hex_9f.Thm_FiniteGraphFreeGroup_graphVertexStarPre_saturated
import Theorems.hex_25.hex_63.Thm_FiniteGraphFreeGroup_graphRealization_image_preimage_eq_of_saturated


set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    (v : V) :
    graphRealizationQuotient ⁻¹' graphVertexStar v = graphVertexStarPre v :=
  graphRealization_image_preimage_eq_of_saturated (graphVertexStarPre_saturated v)
end FiniteGraphFreeGroup

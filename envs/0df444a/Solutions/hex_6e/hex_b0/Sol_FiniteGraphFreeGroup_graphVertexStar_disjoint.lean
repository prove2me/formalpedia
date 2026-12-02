-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphVertexStar_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:07:55.805796+00:00
-- url     : https://prove2.me/submissions/14fab9d1-ba31-41c3-8ff4-fbe7a3bb0cc6

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Theorems.hex_7e.hex_9f.Thm_FiniteGraphFreeGroup_graphVertexStarPre_saturated
import Theorems.hex_2d.hex_fa.Thm_FiniteGraphFreeGroup_graphVertexStarPre_disjoint

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    {v w : V} (hvw : v ≠ w) :
    Disjoint (graphVertexStar v) (graphVertexStar w) := by
  rw [Set.disjoint_left]
  rintro z ⟨a, ha, haz⟩ ⟨b, hb, hbz⟩
  have hrel : Relation.EqvGen
      (graphRealizationGenerator (V := V)) b a :=
    Quotient.exact (hbz.trans haz.symm)
  have hba : b ∈ graphVertexStarPre v :=
    (graphVertexStarPre_saturated v hrel).mpr ha
  exact (Set.disjoint_left.mp
    (graphVertexStarPre_disjoint (v := w) (w := v) hvw.symm)) hb hba
end FiniteGraphFreeGroup

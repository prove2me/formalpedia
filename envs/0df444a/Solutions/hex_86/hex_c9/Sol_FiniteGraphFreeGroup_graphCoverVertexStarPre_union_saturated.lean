-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverVertexStarPre_union_saturated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:07:50.788253+00:00
-- url     : https://prove2.me/submissions/fa3f02e9-64a3-4eb7-8ba4-0ba6d740be10

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Theorems.hex_7e.hex_9f.Thm_FiniteGraphFreeGroup_graphVertexStarPre_saturated

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u}
    [Quiver.{u} V] {root v : V}
    {x y : graphRealizationPre (graphCoverVertex root)}
    (h : Relation.EqvGen
      (graphRealizationGenerator (V := graphCoverVertex root)) x y) :
    ((x ∈ ⋃ z : graphCoverVertexOver root v, graphVertexStarPre z.1) ↔
      y ∈ ⋃ z : graphCoverVertexOver root v, graphVertexStarPre z.1) := by
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨z, hz⟩
    exact Set.mem_iUnion.mpr ⟨z, (graphVertexStarPre_saturated z.1 h).mp hz⟩
  · intro hy
    rcases Set.mem_iUnion.mp hy with ⟨z, hz⟩
    exact Set.mem_iUnion.mpr ⟨z, (graphVertexStarPre_saturated z.1 h).mpr hz⟩
end FiniteGraphFreeGroup

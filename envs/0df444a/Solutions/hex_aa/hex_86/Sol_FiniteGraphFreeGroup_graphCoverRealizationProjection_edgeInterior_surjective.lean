-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverRealizationProjection_edgeInterior_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:14.889152+00:00
-- url     : https://prove2.me/submissions/78761ce4-2fe8-4cb5-aa74-adb2c772ef9e

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Theorems.hex_93.hex_0c.Thm_FiniteGraphFreeGroup_graphHalf_coe
import Theorems.hex_7e.hex_b6.Thm_FiniteGraphFreeGroup_graphHalf_pos
import Theorems.hex_e7.hex_fb.Thm_FiniteGraphFreeGroup_graphHalf_lt_one
import Theorems.hex_d1.hex_e4.Thm_FiniteGraphFreeGroup_graphHalf_not_lt_zero
import Theorems.hex_99.hex_50.Thm_FiniteGraphFreeGroup_one_not_lt_graphHalf
import Theorems.hex_8c.hex_a6.Thm_FiniteGraphFreeGroup_graphEdgePath_mem_graphEdgeInterior
import Theorems.hex_ae.hex_2b.Thm_FiniteGraphFreeGroup_graphRealizationMap_quotient
import Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
import Theorems.hex_65.hex_cc.Thm_FiniteGraphFreeGroup_graphCoverPreMap_vertex
import Theorems.hex_72.hex_25.Thm_FiniteGraphFreeGroup_graphCoverPreMap_edge
import Theorems.hex_de.hex_73.Thm_FiniteGraphFreeGroup_graphRealizationMap_edgePath
import Theorems.hex_db.hex_1e.Thm_FiniteGraphFreeGroup_graphRealizationMap_vertex
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_edgePath
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_vertex


attribute [local simp] FiniteGraphFreeGroup.graphHalf_coe
attribute [local simp] FiniteGraphFreeGroup.graphHalf_pos
attribute [local simp] FiniteGraphFreeGroup.graphHalf_lt_one
attribute [local simp] FiniteGraphFreeGroup.graphHalf_not_lt_zero
attribute [local simp] FiniteGraphFreeGroup.one_not_lt_graphHalf
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_quotient
attribute [local simp] FiniteGraphFreeGroup.graphCoverRootVertex_projection
attribute [local simp] FiniteGraphFreeGroup.graphCoverPreMap_vertex
attribute [local simp] FiniteGraphFreeGroup.graphCoverPreMap_edge

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution
    {V : Type u} [Quiver.{u} V] [WeaklyConnected V]
    {root : V} {e : Quiver.Total V}
    (d : graphCoverEdgeOver root e) :
    Set.SurjOn (graphCoverRealizationProjection root)
      (graphEdgeInterior d.1) (graphEdgeInterior e) := by
  intro y hy
  rcases hy with ⟨z, hz, hzy⟩
  cases z with
  | inl zv =>
      simp [graphEdgeInteriorPre] at hz
  | inr z =>
      rcases z with ⟨ze, t⟩
      change ze = graphDiscreteEdge e ∧ t ∈ Ioo (0 : I) 1 at hz
      rcases hz with ⟨rfl, ht⟩
      refine ⟨graphEdgePath d.1 t, ?_, ?_⟩
      · exact graphEdgePath_mem_graphEdgeInterior d.1 ht.1 ht.2
      · calc
          graphCoverRealizationProjection root (graphEdgePath d.1 t) =
              graphEdgePath (graphCoverEdgeProjection root d.1) t := by
            exact graphRealizationMap_edgePath
              (graphCoverProjection root) d.1 t
          _ = graphEdgePath e t := by rw [d.2]
          _ = y := hzy
end FiniteGraphFreeGroup

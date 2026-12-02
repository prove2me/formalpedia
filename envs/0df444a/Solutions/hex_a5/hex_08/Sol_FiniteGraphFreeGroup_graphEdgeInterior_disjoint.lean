-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphEdgeInterior_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:05.134003+00:00
-- url     : https://prove2.me/submissions/d013dc6a-10ce-4177-8e2b-b171e48c872d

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
import Theorems.hex_53.hex_5f.Thm_FiniteGraphFreeGroup_graphEdgeInteriorPre_saturated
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
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    {e f : Quiver.Total V} (hef : e ≠ f) :
    Disjoint (graphEdgeInterior e) (graphEdgeInterior f) := by
  rw [Set.disjoint_left]
  rintro z ⟨a, ha, haz⟩ ⟨b, hb, hbz⟩
  have hrel : Relation.EqvGen
      (graphRealizationGenerator (V := V)) b a :=
    Quotient.exact (hbz.trans haz.symm)
  have hba : b ∈ graphEdgeInteriorPre e :=
    (graphEdgeInteriorPre_saturated e hrel).mpr ha
  cases b with
  | inl bv =>
      simp [graphEdgeInteriorPre] at hba
  | inr bz =>
      rcases bz with ⟨bz, t⟩
      have hbe' : bz = graphDiscreteEdge e ∧ t ∈ Ioo (0 : I) 1 := by
        simpa [graphEdgeInteriorPre] using hba
      have hbe : bz = graphDiscreteEdge e := hbe'.1
      have hbf : bz = graphDiscreteEdge f := by
        have hbf'' : bz = graphDiscreteEdge f ∧ t ∈ Ioo (0 : I) 1 := by
          simpa [graphEdgeInteriorPre] using hb
        exact hbf''.1
      apply hef
      have h := congrArg graphEdgeUnderlying (hbe.symm.trans hbf)
      simpa [graphEdgeUnderlying, graphDiscreteEdge] using h
end FiniteGraphFreeGroup

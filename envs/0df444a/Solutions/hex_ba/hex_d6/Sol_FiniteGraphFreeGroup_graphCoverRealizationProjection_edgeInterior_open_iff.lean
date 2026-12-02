-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverRealizationProjection_edgeInterior_open_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:32.600097+00:00
-- url     : https://prove2.me/submissions/fe82a2a3-3046-4008-a84f-1011490441b4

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
import Theorems.hex_1a.hex_95.Thm_FiniteGraphFreeGroup_graphEdgeInterior_isOpen
import Theorems.hex_22.hex_cf.Thm_FiniteGraphFreeGroup_graphEdgeInterior_preimage
import Theorems.hex_8c.hex_a6.Thm_FiniteGraphFreeGroup_graphEdgePath_mem_graphEdgeInterior
import Theorems.hex_7e.hex_cf.Thm_FiniteGraphFreeGroup_continuous_graphCoverRealizationProjection
import Theorems.hex_ae.hex_2b.Thm_FiniteGraphFreeGroup_graphRealizationMap_quotient
import Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
import Theorems.hex_65.hex_cc.Thm_FiniteGraphFreeGroup_graphCoverPreMap_vertex
import Theorems.hex_72.hex_25.Thm_FiniteGraphFreeGroup_graphCoverPreMap_edge
import Theorems.hex_de.hex_73.Thm_FiniteGraphFreeGroup_graphRealizationMap_edgePath
import Theorems.hex_db.hex_1e.Thm_FiniteGraphFreeGroup_graphRealizationMap_vertex
import Theorems.hex_a7.hex_29.Thm_FiniteGraphFreeGroup_graphRealization_isOpen_iff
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
    (d : graphCoverEdgeOver root e)
    {W : Set (graphRealization V)} (hW : W ⊆ graphEdgeInterior e) :
    IsOpen W ↔ IsOpen
      (graphCoverRealizationProjection root ⁻¹' W ∩
        graphEdgeInterior d.1) := by
  constructor
  · intro hopen
    exact (hopen.preimage
      (continuous_graphCoverRealizationProjection root)).inter
      (graphEdgeInterior_isOpen d.1)
  · intro hopen
    have hbase_pre : IsOpen (graphRealizationQuotient ⁻¹' W) := by
      rw [isOpen_sum_iff]
      constructor
      · change IsOpen {z : WithDiscreteTopology V |
          graphVertex (graphVertexUnderlying z) ∈ W}
        have hempty : {z : WithDiscreteTopology V |
            graphVertex (graphVertexUnderlying z) ∈ W} = ∅ := by
          ext z
          constructor
          · intro hz
            have hi : graphVertex (graphVertexUnderlying z) ∈
                graphEdgeInterior e := hW hz
            have hipre :
                Sum.inl (graphDiscreteVertex (graphVertexUnderlying z)) ∈
                  graphEdgeInteriorPre e := by
              rw [← graphEdgeInterior_preimage]
              exact hi
            simp [graphEdgeInteriorPre] at hipre
          · intro hz
            exact False.elim (by simpa using hz)
        rw [hempty]
        exact isOpen_empty
      · rw [isOpen_sigma_iff]
        intro eb
        let e' : Quiver.Total V := graphEdgeUnderlying eb
        change IsOpen {t : I | graphEdgePath e' t ∈ W}
        by_cases he' : e' = e
        · have hde : graphCoverEdgeProjection root d.1 = e := d.2
          have hopen_d : IsOpen
              ((graphEdgePath d.1) ⁻¹'
                (graphCoverRealizationProjection root ⁻¹' W ∩
                  graphEdgeInterior d.1)) :=
            hopen.preimage (graphEdgePath d.1).continuous
          have hset :
              {t : I | graphEdgePath e' t ∈ W} =
                (graphEdgePath d.1) ⁻¹'
                  (graphCoverRealizationProjection root ⁻¹' W ∩
                    graphEdgeInterior d.1) := by
            ext t
            constructor
            · intro htW
              have htint : t ∈ Ioo (0 : I) 1 := by
                have hi :
                    Sum.inr ⟨graphDiscreteEdge e, t⟩ ∈
                      graphEdgeInteriorPre e := by
                  rw [← graphEdgeInterior_preimage]
                  exact hW (he' ▸ htW)
                simpa [graphEdgeInteriorPre] using hi
              have hmap :
                  graphCoverRealizationProjection root
                      (graphEdgePath d.1 t) = graphEdgePath e t := by
                calc
                  graphCoverRealizationProjection root
                      (graphEdgePath d.1 t) =
                      graphEdgePath (graphCoverEdgeProjection root d.1) t := by
                    exact graphRealizationMap_edgePath
                      (graphCoverProjection root) d.1 t
                  _ = graphEdgePath e t := by rw [hde]
              have hmem : graphEdgePath d.1 t ∈ graphEdgeInterior d.1 :=
                graphEdgePath_mem_graphEdgeInterior d.1 htint.1 htint.2
              have hmapW :
                  graphCoverRealizationProjection root
                      (graphEdgePath d.1 t) ∈ W :=
                hmap.symm ▸ (he' ▸ htW)
              exact ⟨hmapW, hmem⟩
            · rintro ⟨htA, _⟩
              have hmap :
                  graphCoverRealizationProjection root
                      (graphEdgePath d.1 t) = graphEdgePath e t := by
                calc
                  graphCoverRealizationProjection root
                      (graphEdgePath d.1 t) =
                      graphEdgePath (graphCoverEdgeProjection root d.1) t := by
                    exact graphRealizationMap_edgePath
                      (graphCoverProjection root) d.1 t
                  _ = graphEdgePath e t := by rw [hde]
              have htAW :
                  graphCoverRealizationProjection root
                      (graphEdgePath d.1 t) ∈ W := htA
              have htW : graphEdgePath e t ∈ W := hmap ▸ htAW
              exact he'.symm ▸ htW
          rw [hset]
          exact hopen_d
        · have hempty : {t : I | graphEdgePath e' t ∈ W} = ∅ := by
            ext t
            constructor
            · intro htW
              have hi :
                  Sum.inr ⟨graphDiscreteEdge e', t⟩ ∈
                    graphEdgeInteriorPre e := by
                rw [← graphEdgeInterior_preimage]
                exact hW htW
              have hieq : e' = e := by
                have hi' : e' = e ∧ t ∈ Ioo (0 : I) 1 := by
                  simpa [graphEdgeInteriorPre] using hi
                exact hi'.1
              exact (he' hieq).elim
            · intro ht
              exact False.elim (by simpa using ht)
          rw [hempty]
          exact isOpen_empty
    exact graphRealization_isOpen_iff.mpr hbase_pre
end FiniteGraphFreeGroup

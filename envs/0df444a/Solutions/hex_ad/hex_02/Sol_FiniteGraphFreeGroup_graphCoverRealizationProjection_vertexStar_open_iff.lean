-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverRealizationProjection_vertexStar_open_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:29.343015+00:00
-- url     : https://prove2.me/submissions/1c2c4aa7-e7ba-420e-a6ed-2eb4c6e7cc3e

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
import Theorems.hex_1a.hex_6d.Thm_FiniteGraphFreeGroup_graphVertexStar_isOpen
import Theorems.hex_b3.hex_b9.Thm_FiniteGraphFreeGroup_graphVertexStar_preimage
import Theorems.hex_7e.hex_cf.Thm_FiniteGraphFreeGroup_continuous_graphCoverRealizationProjection
import Theorems.hex_ae.hex_2b.Thm_FiniteGraphFreeGroup_graphRealizationMap_quotient
import Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
import Theorems.hex_65.hex_cc.Thm_FiniteGraphFreeGroup_graphCoverPreMap_vertex
import Theorems.hex_72.hex_25.Thm_FiniteGraphFreeGroup_graphCoverPreMap_edge
import Theorems.hex_55.hex_50.Thm_FiniteGraphFreeGroup_graphCover_source_lift
import Theorems.hex_ca.hex_31.Thm_FiniteGraphFreeGroup_graphCover_target_lift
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
    {root v : V} (x : graphCoverVertexOver root v)
    {W : Set (graphRealization V)} (hW : W ⊆ graphVertexStar v) :
    IsOpen W ↔ IsOpen
      (graphCoverRealizationProjection root ⁻¹' W ∩ graphVertexStar x.1) := by
  constructor
  · intro hopen
    exact (hopen.preimage
      (continuous_graphCoverRealizationProjection root)).inter
      (graphVertexStar_isOpen x.1)
  · intro hopen
    have hopen_cover : IsOpen
        (graphRealizationQuotient ⁻¹'
          (graphCoverRealizationProjection root ⁻¹' W ∩
            graphVertexStar x.1)) :=
      (graphRealization_isOpen_iff.mp hopen)
    have hbase_pre : IsOpen (graphRealizationQuotient ⁻¹' W) := by
      rw [isOpen_sum_iff]
      constructor
      · exact isOpen_discrete _
      · rw [isOpen_sigma_iff]
        intro eb
        change IsOpen {t : I | graphEdgePath
          (graphEdgeUnderlying eb) t ∈ W}
        let e : Quiver.Total V := graphEdgeUnderlying eb
        have hdecomp :
            {t : I | graphEdgePath e t ∈ W} =
              {t : I | e.left = v ∧ t < graphHalf ∧
                graphEdgePath e t ∈ W} ∪
              {t : I | e.right = v ∧ graphHalf < t ∧
                graphEdgePath e t ∈ W} := by
          ext t
          constructor
          · intro ht
            have hstar :
                Sum.inr ⟨graphDiscreteEdge e, t⟩ ∈
                  graphVertexStarPre v := by
              rw [← graphVertexStar_preimage]
              exact hW ht
            change ((e.left = v ∧ t < graphHalf) ∨
              (e.right = v ∧ graphHalf < t)) at hstar
            rcases hstar with hstar | hstar
            · exact Or.inl ⟨hstar.1, hstar.2, ht⟩
            · exact Or.inr ⟨hstar.1, hstar.2, ht⟩
          · intro ht
            rcases ht with ht | ht
            · exact ht.2.2
            · exact ht.2.2
        have hsource_open :
            IsOpen {t : I | t < graphHalf ∧ graphEdgePath e t ∈ W} := by
          by_cases hev : e.left = v
          · obtain ⟨d, hdl, hde⟩ := graphCover_source_lift x.1 e
              (x.2.trans hev.symm)
            have hopen_d : IsOpen
                ((graphEdgePath d) ⁻¹'
                  (graphCoverRealizationProjection root ⁻¹' W ∩
                    graphVertexStar x.1)) :=
              hopen.preimage (graphEdgePath d).continuous
            have hset :
                {t : I | t < graphHalf ∧ graphEdgePath e t ∈ W} =
                  (graphEdgePath d) ⁻¹'
                    (graphCoverRealizationProjection root ⁻¹' W ∩
                      graphVertexStar x.1) ∩
                    {t : I | t < graphHalf} := by
              ext t
              constructor
              · rintro ⟨ht, htW⟩
                have hmap :
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                      graphEdgePath e t := by
                  calc
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                        graphEdgePath
                          (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) t := by
                      exact graphRealizationMap_edgePath
                        (graphCoverProjection root) d t
                    _ = graphEdgePath e t := by rw [hde]
                have hmem : graphEdgePath d t ∈ graphVertexStar x.1 := by
                  refine ⟨Sum.inr ⟨graphDiscreteEdge d, t⟩, ?_, rfl⟩
                  simp [graphVertexStarPre, graphEdgeUnderlying,
                    graphDiscreteEdge, hdl, ht]
                have hmapW :
                    graphCoverRealizationProjection root (graphEdgePath d t) ∈ W :=
                  hmap.symm ▸ htW
                exact ⟨⟨hmapW, hmem⟩, ht⟩
              · rintro ⟨htA, ht⟩
                have hmap :
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                      graphEdgePath e t := by
                  calc
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                        graphEdgePath
                          (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) t := by
                      exact graphRealizationMap_edgePath
                        (graphCoverProjection root) d t
                    _ = graphEdgePath e t := by rw [hde]
                exact ⟨ht, hmap ▸ htA.1⟩
            rw [hset]
            exact hopen_d.inter isOpen_Iio
          · have hempty : {t : I |
                t < graphHalf ∧ graphEdgePath e t ∈ W} = ∅ := by
              ext t
              constructor
              · rintro ⟨ht, htW⟩
                have hstar :
                    Sum.inr ⟨graphDiscreteEdge e, t⟩ ∈
                      graphVertexStarPre v := by
                  rw [← graphVertexStar_preimage]
                  exact hW htW
                change ((e.left = v ∧ t < graphHalf) ∨
                  (e.right = v ∧ graphHalf < t)) at hstar
                rcases hstar with hstar | hstar
                · exact (hev hstar.1).elim
                · exact (not_lt_of_ge (le_of_lt hstar.2)) ht
              · intro ht
                exact False.elim (by simpa using ht)
            rw [hempty]
            exact isOpen_empty
        have htarget_open :
            IsOpen {t : I | graphHalf < t ∧ graphEdgePath e t ∈ W} := by
          by_cases hev : e.right = v
          · obtain ⟨d, hdr, hde⟩ := graphCover_target_lift x.1 e
              (hev.trans x.2.symm)
            have hopen_d : IsOpen
                ((graphEdgePath d) ⁻¹'
                  (graphCoverRealizationProjection root ⁻¹' W ∩
                    graphVertexStar x.1)) :=
              hopen.preimage (graphEdgePath d).continuous
            have hset :
                {t : I | graphHalf < t ∧ graphEdgePath e t ∈ W} =
                  (graphEdgePath d) ⁻¹'
                    (graphCoverRealizationProjection root ⁻¹' W ∩
                      graphVertexStar x.1) ∩
                    {t : I | graphHalf < t} := by
              ext t
              constructor
              · rintro ⟨ht, htW⟩
                have hmap :
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                      graphEdgePath e t := by
                  calc
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                        graphEdgePath
                          (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) t := by
                      exact graphRealizationMap_edgePath
                        (graphCoverProjection root) d t
                    _ = graphEdgePath e t := by rw [hde]
                have hmem : graphEdgePath d t ∈ graphVertexStar x.1 := by
                  refine ⟨Sum.inr ⟨graphDiscreteEdge d, t⟩, ?_, rfl⟩
                  simp [graphVertexStarPre, graphEdgeUnderlying,
                    graphDiscreteEdge, hdr, ht]
                have hmapW :
                    graphCoverRealizationProjection root (graphEdgePath d t) ∈ W :=
                  hmap.symm ▸ htW
                exact ⟨⟨hmapW, hmem⟩, ht⟩
              · rintro ⟨htA, ht⟩
                have hmap :
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                      graphEdgePath e t := by
                  calc
                    graphCoverRealizationProjection root (graphEdgePath d t) =
                        graphEdgePath
                          (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) t := by
                      exact graphRealizationMap_edgePath
                        (graphCoverProjection root) d t
                    _ = graphEdgePath e t := by rw [hde]
                exact ⟨ht, hmap ▸ htA.1⟩
            rw [hset]
            exact hopen_d.inter isOpen_Ioi
          · have hempty : {t : I |
                graphHalf < t ∧ graphEdgePath e t ∈ W} = ∅ := by
              ext t
              constructor
              · rintro ⟨ht, htW⟩
                have hstar :
                    Sum.inr ⟨graphDiscreteEdge e, t⟩ ∈
                      graphVertexStarPre v := by
                  rw [← graphVertexStar_preimage]
                  exact hW htW
                change ((e.left = v ∧ t < graphHalf) ∨
                  (e.right = v ∧ graphHalf < t)) at hstar
                rcases hstar with hstar | hstar
                · exact (not_lt_of_ge (le_of_lt hstar.2)) ht
                · exact (hev hstar.1).elim
              · intro ht
                exact False.elim (by simpa using ht)
            rw [hempty]
            exact isOpen_empty
        have hsource' : IsOpen {t : I |
            e.left = v ∧ t < graphHalf ∧ graphEdgePath e t ∈ W} := by
          by_cases hev : e.left = v
          · simpa [hev] using hsource_open
          · simp [hev]
        have htarget' : IsOpen {t : I |
            e.right = v ∧ graphHalf < t ∧ graphEdgePath e t ∈ W} := by
          by_cases hev : e.right = v
          · simpa [hev] using htarget_open
          · simp [hev]
        rw [hdecomp]
        exact hsource'.union htarget'
    exact graphRealization_isOpen_iff.mpr hbase_pre
end FiniteGraphFreeGroup

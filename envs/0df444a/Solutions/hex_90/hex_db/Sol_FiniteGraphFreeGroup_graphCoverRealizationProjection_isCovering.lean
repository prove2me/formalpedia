-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverRealizationProjection_isCovering
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:09:46.767286+00:00
-- url     : https://prove2.me/submissions/22e8275f-c098-4e42-9307-f323186a644a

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
import Theorems.hex_d2.hex_35.Thm_FiniteGraphFreeGroup_graphVertex_mem_graphVertexStar
import Theorems.hex_1a.hex_95.Thm_FiniteGraphFreeGroup_graphEdgeInterior_isOpen
import Theorems.hex_8c.hex_a6.Thm_FiniteGraphFreeGroup_graphEdgePath_mem_graphEdgeInterior
import Theorems.hex_ae.hex_2b.Thm_FiniteGraphFreeGroup_graphRealizationMap_quotient
import Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
import Theorems.hex_31.hex_f7.Thm_FiniteGraphFreeGroup_graphCoverVertexOver_nonempty
import Theorems.hex_cf.hex_5d.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_vertexStar_preimage
import Theorems.hex_65.hex_cc.Thm_FiniteGraphFreeGroup_graphCoverPreMap_vertex
import Theorems.hex_72.hex_25.Thm_FiniteGraphFreeGroup_graphCoverPreMap_edge
import Theorems.hex_6e.hex_b0.Thm_FiniteGraphFreeGroup_graphVertexStar_disjoint
import Theorems.hex_9e.hex_4e.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_vertexStar_injective
import Theorems.hex_0d.hex_10.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_vertexStar_surjective
import Theorems.hex_ad.hex_02.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_vertexStar_open_iff
import Theorems.hex_a5.hex_08.Thm_FiniteGraphFreeGroup_graphEdgeInterior_disjoint
import Theorems.hex_2a.hex_23.Thm_FiniteGraphFreeGroup_graphCoverEdgeOver_nonempty
import Theorems.hex_0f.hex_12.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_edgeInterior_injective
import Theorems.hex_aa.hex_86.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_edgeInterior_surjective
import Theorems.hex_ba.hex_d6.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_edgeInterior_open_iff
import Theorems.hex_c0.hex_7e.Thm_FiniteGraphFreeGroup_graphCoverRealizationProjection_edgeInterior_preimage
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
    (root : V) :
    IsCoveringMap (graphCoverRealizationProjection root) := by
  have hvertex : ∀ v : V,
      IsEvenlyCovered (graphCoverRealizationProjection root)
        (graphVertex v) (graphCoverVertexOver root v) := by
    intro v
    letI : Nonempty (graphCoverVertexOver root v) :=
      graphCoverVertexOver_nonempty root v
    letI : Nonempty (graphCoverRealization root) := by
      rcases (inferInstance : Nonempty (graphCoverVertexOver root v)) with ⟨x⟩
      exact ⟨graphVertex x.1⟩
    let t := (graphVertexStar_isOpen (v := v)).trivializationDiscrete
      (fun x : graphCoverVertexOver root v => graphVertexStar x.1)
      (graphVertexStar v)
      (fun x {W} hW =>
        graphCoverRealizationProjection_vertexStar_open_iff x hW)
      (fun x => graphCoverRealizationProjection_vertexStar_injective x)
      (fun x => graphCoverRealizationProjection_vertexStar_surjective x)
      (by
        intro x y hxy
        have hxy' : x.1 ≠ y.1 := by
          intro h
          apply hxy
          exact Subtype.ext h
        exact graphVertexStar_disjoint hxy')
      (by
        rw [graphCoverRealizationProjection_vertexStar_preimage])
    exact IsEvenlyCovered.of_trivialization
      (t := t) (graphVertex_mem_graphVertexStar v)
  have hedge : ∀ (e : Quiver.Total V) {y : graphRealization V},
      y ∈ graphEdgeInterior e →
        IsEvenlyCovered (graphCoverRealizationProjection root) y
          (graphCoverEdgeOver root e) := by
    intro e y hy
    letI : Nonempty (graphCoverEdgeOver root e) :=
      graphCoverEdgeOver_nonempty e
    letI : Nonempty (graphCoverRealization root) := by
      rcases (inferInstance : Nonempty (graphCoverEdgeOver root e)) with ⟨d⟩
      exact ⟨graphEdgePath d.1 graphHalf⟩
    let t := (graphEdgeInterior_isOpen e).trivializationDiscrete
      (fun d : graphCoverEdgeOver root e => graphEdgeInterior d.1)
      (graphEdgeInterior e)
      (fun d {W} hW =>
        graphCoverRealizationProjection_edgeInterior_open_iff d hW)
      (fun d => graphCoverRealizationProjection_edgeInterior_injective d.1)
      (fun d => graphCoverRealizationProjection_edgeInterior_surjective d)
      (by
        intro d₁ d₂ hd
        have hval : d₁.1 ≠ d₂.1 := by
          intro h
          apply hd
          exact Subtype.ext h
        exact graphEdgeInterior_disjoint hval)
      (by
        rw [graphCoverRealizationProjection_edgeInterior_preimage])
    exact IsEvenlyCovered.of_trivialization (t := t) hy
  intro y
  refine Quotient.inductionOn y ?_
  intro z
  cases z with
  | inl v =>
      have hv : graphRealizationQuotient (Sum.inl v) =
          graphVertex (graphVertexUnderlying v) := by
        have hv' : v = graphDiscreteVertex (graphVertexUnderlying v) := by
          simpa [graphDiscreteVertex, graphVertexUnderlying] using
            (WithTopology.toTopology_ofTopology v).symm
        calc
          graphRealizationQuotient (Sum.inl v) =
              graphRealizationQuotient (Sum.inl
                (graphDiscreteVertex (graphVertexUnderlying v))) := by rw [hv']
          _ = graphVertex (graphVertexUnderlying v) := rfl
      change IsEvenlyCovered (graphCoverRealizationProjection root)
        (graphRealizationQuotient (Sum.inl v))
        (graphCoverRealizationProjection root ⁻¹'
          {graphRealizationQuotient (Sum.inl v)})
      rw [hv]
      exact (hvertex (graphVertexUnderlying v)).to_isEvenlyCovered_preimage
  | inr z =>
      rcases z with ⟨ze, t⟩
      let e : Quiver.Total V := graphEdgeUnderlying ze
      have hze : ze = graphDiscreteEdge e := by
        simpa [e, graphDiscreteEdge, graphEdgeUnderlying] using
          (WithTopology.toTopology_ofTopology ze).symm
      by_cases ht0 : t = 0
      · subst t
        have hp : graphRealizationQuotient (Sum.inr
            ⟨ze, (0 : I)⟩) = graphVertex e.left := by
          calc
            graphRealizationQuotient (Sum.inr ⟨ze, (0 : I)⟩) =
                graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, (0 : I)⟩) := by rw [hze]
            _ = graphEdgePath e 0 := rfl
            _ = graphVertex e.left := graphEdgePath_zero e
        change IsEvenlyCovered (graphCoverRealizationProjection root)
          (graphRealizationQuotient (Sum.inr ⟨ze, (0 : I)⟩))
          (graphCoverRealizationProjection root ⁻¹'
            {graphRealizationQuotient (Sum.inr ⟨ze, (0 : I)⟩)})
        rw [hp]
        exact (hvertex e.left).to_isEvenlyCovered_preimage
      · by_cases ht1 : t = 1
        · subst t
          have hp : graphRealizationQuotient (Sum.inr
              ⟨ze, (1 : I)⟩) = graphVertex e.right := by
            calc
              graphRealizationQuotient (Sum.inr ⟨ze, (1 : I)⟩) =
                  graphRealizationQuotient (Sum.inr
                    ⟨graphDiscreteEdge e, (1 : I)⟩) := by rw [hze]
              _ = graphEdgePath e 1 := rfl
              _ = graphVertex e.right := graphEdgePath_one e
          change IsEvenlyCovered (graphCoverRealizationProjection root)
            (graphRealizationQuotient (Sum.inr ⟨ze, (1 : I)⟩))
            (graphCoverRealizationProjection root ⁻¹'
              {graphRealizationQuotient (Sum.inr ⟨ze, (1 : I)⟩)})
          rw [hp]
          exact (hvertex e.right).to_isEvenlyCovered_preimage
        · have ht0' : 0 < t := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          have ht1' : t < 1 := lt_of_le_of_ne t.2.2 ht1
          have hy : graphRealizationQuotient (Sum.inr ⟨ze, t⟩) ∈
              graphEdgeInterior e := by
            rw [hze]
            exact graphEdgePath_mem_graphEdgeInterior e ht0' ht1'
          exact (hedge e hy).to_isEvenlyCovered_preimage
end FiniteGraphFreeGroup

-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverRealizationProjection_vertexStar_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:09:11.659664+00:00
-- url     : https://prove2.me/submissions/f62631f5-9880-4785-a293-b31dd2b2124a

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
import Theorems.hex_56.hex_4e.Thm_FiniteGraphFreeGroup_graphRealization_eqvGen_interiorLabel
import Theorems.hex_c5.hex_24.Thm_FiniteGraphFreeGroup_graphRealization_interior_eqvGen_eq
import Theorems.hex_e0.hex_6c.Thm_FiniteGraphFreeGroup_graphRealization_vertex_edge_endpoint
import Theorems.hex_ae.hex_2b.Thm_FiniteGraphFreeGroup_graphRealizationMap_quotient
import Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
import Theorems.hex_65.hex_cc.Thm_FiniteGraphFreeGroup_graphCoverPreMap_vertex
import Theorems.hex_72.hex_25.Thm_FiniteGraphFreeGroup_graphCoverPreMap_edge
import Theorems.hex_71.hex_b9.Thm_FiniteGraphFreeGroup_graphCoverStarEquiv_map_eq_of_total_eq
import Theorems.hex_f6.hex_31.Thm_FiniteGraphFreeGroup_graphCoverCostarEquiv_map_eq_of_total_eq
import Theorems.hex_a5.hex_a3.Thm_FiniteGraphFreeGroup_graphCover_total_eq_of_star_eq
import Theorems.hex_85.hex_57.Thm_FiniteGraphFreeGroup_graphCover_total_eq_of_costar_eq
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
    {V : Type u} [Quiver.{u} V] {root v : V}
    (x : graphCoverVertexOver root v) :
    Set.InjOn (graphCoverRealizationProjection root)
      (graphVertexStar x.1) := by
  intro a ha b hb hab
  rcases ha with ⟨a₀, ha₀, rfl⟩
  rcases hb with ⟨b₀, hb₀, rfl⟩
  have hbase :
      graphRealizationQuotient
          (graphRealizationPreMap (graphCoverProjection root) a₀) =
        graphRealizationQuotient
          (graphRealizationPreMap (graphCoverProjection root) b₀) := by
    change graphCoverRealizationProjection root
        (graphRealizationQuotient a₀) =
      graphCoverRealizationProjection root (graphRealizationQuotient b₀) at hab
    simpa only [graphRealizationMap_quotient,
      graphCoverRealizationProjection] using hab
  cases a₀ with
  | inl av =>
      have hav : graphVertexUnderlying av = x.1 := by
        simpa [graphVertexStarPre] using ha₀
      cases b₀ with
      | inl bv =>
          have hbv : graphVertexUnderlying bv = x.1 := by
            simpa [graphVertexStarPre] using hb₀
          have hv : graphVertexUnderlying av = graphVertexUnderlying bv :=
            hav.trans hbv.symm
          exact congrArg graphVertex hv
      | inr bz =>
          rcases bz with ⟨bz, t⟩
          let e : Quiver.Total (graphCoverVertex root) := graphEdgeUnderlying bz
          change ((e.left = x.1 ∧ t < graphHalf) ∨
            (e.right = x.1 ∧ graphHalf < t)) at hb₀
          have hbase' :
              graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex (graphVertexUnderlying av).1)) =
                graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge
                    ⟨e.left.1, e.right.1, e.hom.1⟩, t⟩) := by
            simpa [graphRealizationPreMap, graphCoverProjection,
              graphVertexUnderlying, graphDiscreteVertex,
              graphEdgeUnderlying, graphDiscreteEdge, e] using hbase
          have ezero :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge e, 0⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex e.left)) := by
            exact graphEdgePath_zero e
          have eone :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge e, 1⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex e.right)) := by
            exact graphEdgePath_one e
          have hbz : bz = graphDiscreteEdge e := by
            simpa [e, graphDiscreteEdge, graphEdgeUnderlying] using
              (WithTopology.toTopology_ofTopology bz).symm
          rw [hbz]
          rcases graphRealization_vertex_edge_endpoint hbase' with ht | ht
          · have hes : e.left = x.1 := by
              rcases hb₀ with hb₀ | hb₀
              · exact hb₀.1
              · exfalso
                exact (not_lt_of_ge (le_of_lt graphHalf_pos))
                  (ht ▸ hb₀.2)
            calc
              graphRealizationQuotient (Sum.inl (graphDiscreteVertex
                  (graphVertexUnderlying av))) =
                  graphRealizationQuotient (Sum.inl (graphDiscreteVertex e.left)) := by
                    exact congrArg (fun z : graphCoverVertex root =>
                      graphRealizationQuotient
                        (Sum.inl (graphDiscreteVertex z)))
                      (hav.trans hes.symm)
              _ = graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, 0⟩) := ezero.symm
              _ = graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, t⟩) := by rw [ht]
          · have het : e.right = x.1 := by
              rcases hb₀ with hb₀ | hb₀
              · exfalso
                exact (not_lt_of_ge (le_of_lt graphHalf_lt_one))
                  (ht ▸ hb₀.2)
              · exact hb₀.1
            calc
              graphRealizationQuotient (Sum.inl (graphDiscreteVertex
                  (graphVertexUnderlying av))) =
                  graphRealizationQuotient (Sum.inl (graphDiscreteVertex e.right)) := by
                    exact congrArg (fun z : graphCoverVertex root =>
                      graphRealizationQuotient
                        (Sum.inl (graphDiscreteVertex z)))
                      (hav.trans het.symm)
              _ = graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, 1⟩) := eone.symm
              _ = graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, t⟩) := by rw [ht]
  | inr az =>
      rcases az with ⟨az, t⟩
      let e : Quiver.Total (graphCoverVertex root) := graphEdgeUnderlying az
      change ((e.left = x.1 ∧ t < graphHalf) ∨
        (e.right = x.1 ∧ graphHalf < t)) at ha₀
      cases b₀ with
      | inl bv =>
          have hbv : graphVertexUnderlying bv = x.1 := by
            simpa [graphVertexStarPre] using hb₀
          have hbase' :
              graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex (graphVertexUnderlying bv).1)) =
                graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge
                    ⟨e.left.1, e.right.1, e.hom.1⟩, t⟩) := by
            simpa [graphRealizationPreMap, graphCoverProjection,
              graphVertexUnderlying, graphDiscreteVertex,
              graphEdgeUnderlying, graphDiscreteEdge, e] using hbase.symm
          have ezero :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge e, 0⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex e.left)) := by
            exact graphEdgePath_zero e
          have eone :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge e, 1⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex e.right)) := by
            exact graphEdgePath_one e
          have haz : az = graphDiscreteEdge e := by
            simpa [e, graphDiscreteEdge, graphEdgeUnderlying] using
              (WithTopology.toTopology_ofTopology az).symm
          rw [haz]
          rcases graphRealization_vertex_edge_endpoint hbase' with ht | ht
          · have hes : e.left = x.1 := by
              rcases ha₀ with ha₀ | ha₀
              · exact ha₀.1
              · exfalso
                exact (not_lt_of_ge (le_of_lt graphHalf_pos))
                  (ht ▸ ha₀.2)
            calc
              graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, t⟩) =
                  graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, 0⟩) := by rw [ht]
              _ = graphRealizationQuotient (Sum.inl (graphDiscreteVertex e.left)) :=
                ezero
              _ = graphRealizationQuotient (Sum.inl (graphDiscreteVertex
                  (graphVertexUnderlying bv))) := by
                    exact congrArg (fun z : graphCoverVertex root =>
                      graphRealizationQuotient
                        (Sum.inl (graphDiscreteVertex z)))
                      (hes.trans hbv.symm)
          · have het : e.right = x.1 := by
              rcases ha₀ with ha₀ | ha₀
              · exfalso
                exact (not_lt_of_ge (le_of_lt graphHalf_lt_one))
                  (ht ▸ ha₀.2)
              · exact ha₀.1
            calc
              graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, t⟩) =
                  graphRealizationQuotient (Sum.inr
                  ⟨graphDiscreteEdge e, 1⟩) := by rw [ht]
              _ = graphRealizationQuotient (Sum.inl (graphDiscreteVertex e.right)) :=
                eone
              _ = graphRealizationQuotient (Sum.inl (graphDiscreteVertex
                  (graphVertexUnderlying bv))) := by
                    exact congrArg (fun z : graphCoverVertex root =>
                      graphRealizationQuotient
                        (Sum.inl (graphDiscreteVertex z)))
                      (het.trans hbv.symm)
      | inr bz =>
          rcases bz with ⟨bz, t'⟩
          let f : Quiver.Total (graphCoverVertex root) := graphEdgeUnderlying bz
          change ((f.left = x.1 ∧ t' < graphHalf) ∨
            (f.right = x.1 ∧ graphHalf < t')) at hb₀
          have hbase' :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge
                    ⟨e.left.1, e.right.1, e.hom.1⟩, t⟩) =
                graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge
                    ⟨f.left.1, f.right.1, f.hom.1⟩, t'⟩) := by
            simpa [graphRealizationPreMap, graphCoverProjection,
              graphEdgeUnderlying, graphDiscreteEdge, e, f] using hbase
          have ezero (d : Quiver.Total (graphCoverVertex root)) :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge d, 0⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex d.left)) := by
            exact graphEdgePath_zero d
          have eone (d : Quiver.Total (graphCoverVertex root)) :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge d, 1⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex d.right)) := by
            exact graphEdgePath_one d
          have bezero (d : Quiver.Total V) :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge d, 0⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex d.left)) := by
            exact graphEdgePath_zero d
          have beone (d : Quiver.Total V) :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge d, 1⟩) =
                graphRealizationQuotient
                  (Sum.inl (graphDiscreteVertex d.right)) := by
            exact graphEdgePath_one d
          let eb : Quiver.Total V :=
            ⟨e.left.1, e.right.1, e.hom.1⟩
          let fb : Quiver.Total V :=
            ⟨f.left.1, f.right.1, f.hom.1⟩
          have hbase'' :
              graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge eb, t⟩) =
                graphRealizationQuotient
                  (Sum.inr ⟨graphDiscreteEdge fb, t'⟩) := by
            simpa [eb, fb] using hbase'
          have haz : az = graphDiscreteEdge e := by
            simpa [e, graphDiscreteEdge, graphEdgeUnderlying] using
              (WithTopology.toTopology_ofTopology az).symm
          have hbz : bz = graphDiscreteEdge f := by
            simpa [f, graphDiscreteEdge, graphEdgeUnderlying] using
              (WithTopology.toTopology_ofTopology bz).symm
          rw [haz, hbz]
          by_cases ht0 : t = 0
          · have hvertex :
                graphRealizationQuotient (Sum.inl (graphDiscreteVertex eb.left)) =
                  graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge
                    fb, t'⟩) := by
                have hbase0 :
                    graphRealizationQuotient
                        (Sum.inr ⟨graphDiscreteEdge eb, 0⟩) =
                      graphRealizationQuotient
                        (Sum.inr ⟨graphDiscreteEdge fb, t'⟩) := by
                  simpa [ht0] using hbase''
                exact (bezero eb).symm.trans hbase0
            rcases graphRealization_vertex_edge_endpoint hvertex with ht'0 | ht'1
            · have he : e.left = x.1 := by
                rcases ha₀ with ha₀ | ha₀
                · exact ha₀.1
                · exfalso
                  exact (not_lt_of_ge (le_of_lt graphHalf_pos)) (ht0 ▸ ha₀.2)
              have hf : f.left = x.1 := by
                rcases hb₀ with hb₀ | hb₀
                · exact hb₀.1
                · exfalso
                  exact (not_lt_of_ge (le_of_lt graphHalf_pos)) (ht'0 ▸ hb₀.2)
              calc
                graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩) =
                    graphRealizationQuotient (Sum.inl (graphDiscreteVertex x.1)) := by
                      rw [ht0]
                      exact (ezero e).trans (congrArg graphVertex he)
                _ = graphRealizationQuotient (Sum.inr
                    ⟨graphDiscreteEdge f, t'⟩) := by
                      rw [ht'0]
                      exact (congrArg graphVertex hf.symm).trans (ezero f).symm
            · have he : e.left = x.1 := by
                rcases ha₀ with ha₀ | ha₀
                · exact ha₀.1
                · exfalso
                  exact (not_lt_of_ge (le_of_lt graphHalf_pos)) (ht0 ▸ ha₀.2)
              have hf : f.right = x.1 := by
                rcases hb₀ with hb₀ | hb₀
                · exfalso
                  exact (not_lt_of_ge (le_of_lt graphHalf_lt_one)) (ht'1 ▸ hb₀.2)
                · exact hb₀.1
              calc
                graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩) =
                    graphRealizationQuotient (Sum.inl (graphDiscreteVertex x.1)) := by
                      rw [ht0]
                      exact (ezero e).trans (congrArg graphVertex he)
                _ = graphRealizationQuotient (Sum.inr
                    ⟨graphDiscreteEdge f, t'⟩) := by
                      rw [ht'1]
                      exact (congrArg graphVertex hf.symm).trans (eone f).symm
          · by_cases ht1 : t = 1
            · have hvertex :
                  graphRealizationQuotient (Sum.inl (graphDiscreteVertex eb.right)) =
                    graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge
                      fb, t'⟩) := by
                  have hbase1 :
                      graphRealizationQuotient
                          (Sum.inr ⟨graphDiscreteEdge eb, 1⟩) =
                        graphRealizationQuotient
                          (Sum.inr ⟨graphDiscreteEdge fb, t'⟩) := by
                    simpa [ht1] using hbase''
                  exact (beone eb).symm.trans hbase1
              rcases graphRealization_vertex_edge_endpoint hvertex with ht'0 | ht'1
              · have he : e.right = x.1 := by
                  rcases ha₀ with ha₀ | ha₀
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt graphHalf_lt_one)) (ht1 ▸ ha₀.2)
                  · exact ha₀.1
                have hf : f.left = x.1 := by
                  rcases hb₀ with hb₀ | hb₀
                  · exact hb₀.1
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt graphHalf_pos)) (ht'0 ▸ hb₀.2)
                calc
                  graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩) =
                      graphRealizationQuotient (Sum.inl (graphDiscreteVertex x.1)) := by
                        rw [ht1]
                        exact (eone e).trans (congrArg graphVertex he)
                  _ = graphRealizationQuotient (Sum.inr
                      ⟨graphDiscreteEdge f, t'⟩) := by
                        rw [ht'0]
                        exact (congrArg graphVertex hf.symm).trans (ezero f).symm
              · have he : e.right = x.1 := by
                  rcases ha₀ with ha₀ | ha₀
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt graphHalf_lt_one)) (ht1 ▸ ha₀.2)
                  · exact ha₀.1
                have hf : f.right = x.1 := by
                  rcases hb₀ with hb₀ | hb₀
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt graphHalf_lt_one)) (ht'1 ▸ hb₀.2)
                  · exact hb₀.1
                calc
                  graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge e, t⟩) =
                      graphRealizationQuotient (Sum.inl (graphDiscreteVertex x.1)) := by
                        rw [ht1]
                        exact (eone e).trans (congrArg graphVertex he)
                  _ = graphRealizationQuotient (Sum.inr
                      ⟨graphDiscreteEdge f, t'⟩) := by
                        rw [ht'1]
                        exact (congrArg graphVertex hf.symm).trans (eone f).symm
            · have ht0' : 0 < t := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
              have ht1' : t < 1 := lt_of_le_of_ne t.2.2 ht1
              have ht0ne : t' ≠ 0 := by
                intro ht'
                have hl := graphRealization_eqvGen_interiorLabel
                  (Quotient.exact hbase'')
                simp [graphRealizationInteriorLabel, ht0, ht1, ht'] at hl
              have ht1ne : t' ≠ 1 := by
                intro ht'
                have hl := graphRealization_eqvGen_interiorLabel
                  (Quotient.exact hbase'')
                simp [graphRealizationInteriorLabel, ht0, ht1, ht'] at hl
              have heq := graphRealization_interior_eqvGen_eq
                ht0' ht1' (by
                  exact lt_of_le_of_ne t'.2.1 (Ne.symm ht0ne))
                (by
                  exact lt_of_le_of_ne t'.2.2 ht1ne)
                (Quotient.exact hbase'')
              have hteq : t = t' := heq.2
              have hside : t < graphHalf ∨ graphHalf < t := by
                rcases ha₀ with ha₀ | ha₀
                · exact Or.inl ha₀.2
                · exact Or.inr ha₀.2
              rcases hside with hside | hside
              · have he : e.left = x.1 := by
                  rcases ha₀ with ha₀ | ha₀
                  · exact ha₀.1
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt hside)) ha₀.2
                have hf : f.left = x.1 := by
                  rcases hb₀ with hb₀ | hb₀
                  · exact hb₀.1
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt hside))
                      (hteq ▸ hb₀.2)
                let se : Quiver.Star x.1 := ⟨e.right, he ▸ e.hom⟩
                let sf : Quiver.Star x.1 := ⟨f.right, hf ▸ f.hom⟩
                have hstar :
                    se = sf := by
                  apply (graphCoverStarEquiv root x.1).injective
                  simpa [se, sf] using
                    (graphCoverStarEquiv_map_eq_of_total_eq x.1 e f he hf heq.1)
                have hedge : e = f := by
                  exact graphCover_total_eq_of_star_eq x.1 e f he hf (by
                    simpa [se, sf, he, hf] using hstar)
                simpa [hedge, hteq]
              · have he : e.right = x.1 := by
                  rcases ha₀ with ha₀ | ha₀
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt hside)) ha₀.2
                  · exact ha₀.1
                have hf : f.right = x.1 := by
                  rcases hb₀ with hb₀ | hb₀
                  · exfalso
                    exact (not_lt_of_ge (le_of_lt hside))
                      (hteq ▸ hb₀.2)
                  · exact hb₀.1
                let ce : Quiver.Costar x.1 := ⟨e.left, he ▸ e.hom⟩
                let cf : Quiver.Costar x.1 := ⟨f.left, hf ▸ f.hom⟩
                have hcostar :
                    ce = cf := by
                  apply (graphCoverCostarEquiv root x.1).injective
                  simpa [ce, cf] using
                    (graphCoverCostarEquiv_map_eq_of_total_eq x.1 e f he hf heq.1)
                have hedge : e = f := by
                  exact graphCover_total_eq_of_costar_eq x.1 e f he hf (by
                    simpa [ce, cf, he, hf] using hcostar)
                simpa [hedge, hteq]
end FiniteGraphFreeGroup

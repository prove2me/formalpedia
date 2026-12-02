-- Prove2me | solution 1 for SquareMaximality.Dual.rectangleDual_boundedFace_reachable_exterior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:29:51.088703+00:00
-- url     : https://prove2.me/submissions/c473702c-9552-4620-8c7e-30b1e6927543

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Theorems.hex_4e.hex_56.Thm_SquareMaximality_Dual_rectangleDual_horizontal_ends
import Theorems.hex_78.hex_ec.Thm_SquareMaximality_Dual_rectangleDual_vertical_ends
import Theorems.hex_1c.hex_78.Thm_SquareMaximality_Dual_card_boundedFace
import Theorems.hex_a5.hex_96.Thm_SquareMaximality_Dual_card_rectangleDualVertex
import Theorems.hex_30.hex_03.Thm_SquareMaximality_Dual_card_horizontalEdge
import Theorems.hex_2d.hex_f4.Thm_SquareMaximality_Dual_card_verticalEdge
import Theorems.hex_bb.hex_dd.Thm_SquareMaximality_Dual_card_rectangleEdge
import Theorems.hex_58.hex_fb.Thm_SquareMaximality_Dual_horizontalBelow_eq_none_iff
import Theorems.hex_01.hex_d6.Thm_SquareMaximality_Dual_horizontalAbove_eq_none_iff
import Theorems.hex_1d.hex_03.Thm_SquareMaximality_Dual_verticalLeft_eq_none_iff
import Theorems.hex_73.hex_cc.Thm_SquareMaximality_Dual_verticalRight_eq_none_iff
import Theorems.hex_dd.hex_ea.Thm_SquareMaximality_Dual_rectangleDual_adj_exterior_bottom
import Theorems.hex_e5.hex_9e.Thm_SquareMaximality_Dual_rectangleDual_adj_face_succ
import Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
import Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
import Theorems.hex_f1.hex_93.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_adjacencyMultiplicity
import Theorems.hex_32.hex_21.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_connected
import Theorems.hex_19.hex_f8.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_degree
import Theorems.hex_f2.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_ends
import Theorems.hex_9b.hex_77.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_isLink
import Theorems.hex_a4.hex_1e.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_laplacian
import Theorems.hex_fe.hex_35.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_reducedLaplacian
import Theorems.hex_db.hex_d5.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_spanningTreeCount
import Theorems.hex_ae.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_toSimpleGraph
import Theorems.hex_ba.hex_bb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_apply
import Theorems.hex_60.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_diagonal
import Theorems.hex_0b.hex_46.Thm_SquareMaximality_Multigraph_LabeledMultigraph_reducedLaplacian_apply
import Theorems.hex_b0.hex_cb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_adj
import Theorems.hex_ef.hex_1f.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_edgeSet
import Theorems.hex_e1.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_isLink
import Theorems.hex_bf.hex_e4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_vertexSet
import Theorems.hex_b3.hex_40.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_adjacencyMultiplicity
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_connected
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_degree
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_laplacian
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_reducedLaplacian
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_spanningTreeCount
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_toSimpleGraph
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_edgeSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj


attribute [local simp] SquareMaximality.Dual.rectangleDual_horizontal_ends
attribute [local simp] SquareMaximality.Dual.rectangleDual_vertical_ends
attribute [local simp] SquareMaximality.Dual.card_boundedFace
attribute [local simp] SquareMaximality.Dual.card_rectangleDualVertex
attribute [local simp] SquareMaximality.Dual.card_horizontalEdge
attribute [local simp] SquareMaximality.Dual.card_verticalEdge
attribute [local simp] SquareMaximality.Dual.card_rectangleEdge
attribute [local simp] SquareMaximality.Dual.horizontalBelow_eq_none_iff
attribute [local simp] SquareMaximality.Dual.horizontalAbove_eq_none_iff
attribute [local simp] SquareMaximality.Dual.verticalLeft_eq_none_iff
attribute [local simp] SquareMaximality.Dual.verticalRight_eq_none_iff

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {r s : ℕ} (hs : 2 ≤ s) (f : BoundedFace r s) :
    (rectangleDual r s).toSimpleGraph.Reachable (some f) none := by
  by_cases hzero : f.2.1 = 0
  · have hf : f = bottomFace hs f.1 := by
      apply Prod.ext
      · rfl
      · apply Fin.ext
        simpa [bottomFace] using hzero
    rw [hf]
    exact (rectangleDual_adj_exterior_bottom hs f.1).reachable.symm
  · have hypos : 0 < f.2.1 := Nat.pos_of_ne_zero hzero
    let lower : BoundedFace r s :=
      (f.1, ⟨f.2.1 - 1, by have := f.2.2; omega⟩)
    have hstep : f.2.1 - 1 + 1 < s - 1 := by
      have := f.2.2
      omega
    have hadj := rectangleDual_adj_face_succ (r := r) (s := s)
      f.1 (y := f.2.1 - 1) hstep
    have hlower : boundedFaceAt f.1 (f.2.1 - 1) (by omega) = lower := by
      rfl
    have hupper : boundedFaceAt f.1 (f.2.1 - 1 + 1) hstep = f := by
      apply Prod.ext
      · rfl
      · apply Fin.ext
        simp [boundedFaceAt]
        omega
    rw [hlower, hupper] at hadj
    exact hadj.reachable.symm.trans
      (solution hs lower)
termination_by f.2.1
end SquareMaximality.Dual

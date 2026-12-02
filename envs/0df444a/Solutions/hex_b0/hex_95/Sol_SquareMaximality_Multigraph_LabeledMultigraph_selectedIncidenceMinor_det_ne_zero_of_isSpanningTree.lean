-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.selectedIncidenceMinor_det_ne_zero_of_isSpanningTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:01:06.119207+00:00
-- url     : https://prove2.me/submissions/9d13071c-e36b-44a7-b5e2-35e451604964

import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
import Theorems.hex_2d.hex_5d.Thm_SquareMaximality_Multigraph_LabeledMultigraph_ends_kirchhoffSource_kirchhoffTarget
import Theorems.hex_e0.hex_ee.Thm_SquareMaximality_Multigraph_LabeledMultigraph_extendAwayByZero_root
import Theorems.hex_7e.hex_b6.Thm_SquareMaximality_Multigraph_LabeledMultigraph_extendAwayByZero_apply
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
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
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
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj


attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.extendAwayByZero_root
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.extendAwayByZero_apply
section
set_option autoImplicit false
namespace SquareMaximality
namespace Multigraph
namespace LabeledMultigraph
open scoped BigOperators Matrix Polynomial
noncomputable section
universe uV uE
variable {V : Type uV} {E : Type uE} [DecidableEq V]
    (G : LabeledMultigraph V E)
private theorem sum_away_indicator_mul [Fintype V] (root a : V)
    (x : AwayFrom root → ℤ) :
    (∑ v : AwayFrom root, (if v.1 = a then (1 : ℤ) else 0) * x v) =
      G.extendAwayByZero root x a := by
  classical
  by_cases ha : a = root
  · subst a
    rw [G.extendAwayByZero_root]
    apply Finset.sum_eq_zero
    intro v _hv
    simp [v.property]
  · rw [Fintype.sum_eq_single (⟨a, ha⟩ : AwayFrom root)]
    · simp [extendAwayByZero, ha]
    · intro v hv
      have hne : v.1 ≠ a := fun h => hv (Subtype.ext h)
      simp [hne]
private theorem selectedIncidenceMinor_transpose_mulVec_apply [Fintype V]
    (root : V) (F : Finset E) (hcard : F.card + 1 = Fintype.card V)
    (x : AwayFrom root → ℤ) (i : AwayFrom root) :
    ((G.selectedIncidenceMinor root F hcard)ᵀ *ᵥ x) i =
      G.extendAwayByZero root x
          (G.kirchhoffSource (G.awayEquivSelectedEdge root F hcard i).1) -
        G.extendAwayByZero root x
          (G.kirchhoffTarget (G.awayEquivSelectedEdge root F hcard i).1) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    selectedIncidenceMinor, Matrix.submatrix_apply, kirchhoffIncidence,
    sub_mul, Finset.sum_sub_distrib]
  rw [sum_away_indicator_mul G, sum_away_indicator_mul G]
private theorem extendAwayByZero_eq_on_selected_edge [Fintype V]
    (root : V) (F : Finset E) (hcard : F.card + 1 = Fintype.card V)
    (x : AwayFrom root → ℤ)
    (hx : (G.selectedIncidenceMinor root F hcard)ᵀ *ᵥ x = 0)
    {e : E} (he : e ∈ F) :
    G.extendAwayByZero root x (G.kirchhoffSource e) =
      G.extendAwayByZero root x (G.kirchhoffTarget e) := by
  let i : AwayFrom root :=
    (G.awayEquivSelectedEdge root F hcard).symm ⟨e, he⟩
  have hi : (G.awayEquivSelectedEdge root F hcard i).1 = e := by
    exact congrArg Subtype.val
      ((G.awayEquivSelectedEdge root F hcard).apply_symm_apply ⟨e, he⟩)
  have hz := congrFun hx i
  rw [selectedIncidenceMinor_transpose_mulVec_apply G] at hz
  simp only [Pi.zero_apply, hi] at hz
  exact sub_eq_zero.mp hz
private theorem extendAwayByZero_eq_of_selected_adj [Fintype V]
    (root : V) (F : Finset E) (hcard : F.card + 1 = Fintype.card V)
    (x : AwayFrom root → ℤ)
    (hx : (G.selectedIncidenceMinor root F hcard)ᵀ *ᵥ x = 0)
    {u v : V} (huv : (G.simpleGraphOn (F : Set E)).Adj u v) :
    G.extendAwayByZero root x u = G.extendAwayByZero root x v := by
  obtain ⟨_hne, e, he, hlink⟩ := huv
  have hedge := extendAwayByZero_eq_on_selected_edge G root F hcard x hx he
  have horient :
      (G.kirchhoffSource e = u ∧ G.kirchhoffTarget e = v) ∨
        (G.kirchhoffSource e = v ∧ G.kirchhoffTarget e = u) := by
    apply Sym2.eq_iff.mp
    calc
      s(G.kirchhoffSource e, G.kirchhoffTarget e) = G.ends e :=
        (G.ends_kirchhoffSource_kirchhoffTarget e).symm
      _ = s(u, v) := hlink
  rcases horient with h | h
  · simpa [h.1, h.2] using hedge
  · simpa [h.1, h.2] using hedge.symm
private theorem extendAwayByZero_eq_of_selected_walk [Fintype V]
    (root : V) (F : Finset E) (hcard : F.card + 1 = Fintype.card V)
    (x : AwayFrom root → ℤ)
    (hx : (G.selectedIncidenceMinor root F hcard)ᵀ *ᵥ x = 0)
    {u v : V} (p : (G.simpleGraphOn (F : Set E)).Walk u v) :
    G.extendAwayByZero root x u = G.extendAwayByZero root x v := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
      exact (extendAwayByZero_eq_of_selected_adj G root F hcard x hx huv).trans ih
private theorem selectedIncidenceMinor_transpose_kernel_eq_zero_of_connected
    [Fintype V] (root : V) (F : Finset E)
    (hcard : F.card + 1 = Fintype.card V)
    (hconn : (G.simpleGraphOn (F : Set E)).Connected)
    (x : AwayFrom root → ℤ)
    (hx : (G.selectedIncidenceMinor root F hcard)ᵀ *ᵥ x = 0) : x = 0 := by
  funext v
  obtain ⟨p⟩ := hconn v.1 root
  have hp := extendAwayByZero_eq_of_selected_walk G root F hcard x hx p
  simpa using hp
end
end LabeledMultigraph
end Multigraph
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped BigOperators Matrix Polynomial
noncomputable section
universe uV uE
variable {V : Type uV} {E : Type uE} [DecidableEq V]
    (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeProofDecidableEqE
attribute [local instance 100] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeProofDecidable
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution
    [Fintype V] (root : V) (F : Finset E)
    (hF : G.IsSpanningTree F) :
    (G.selectedIncidenceMinor root F hF.card_edges_add_one).det ≠ 0 := by
  intro hdet
  let M := G.selectedIncidenceMinor root F hF.card_edges_add_one
  have hdetT : Mᵀ.det = 0 := by
    simpa [Matrix.det_transpose] using hdet
  obtain ⟨x, hxne, hx⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdetT
  apply hxne
  exact selectedIncidenceMinor_transpose_kernel_eq_zero_of_connected
    G root F hF.card_edges_add_one hF.selected_connected x hx
end SquareMaximality.Multigraph.LabeledMultigraph

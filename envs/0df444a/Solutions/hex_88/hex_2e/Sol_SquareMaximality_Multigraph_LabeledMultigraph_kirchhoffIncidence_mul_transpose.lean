-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.kirchhoffIncidence_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:00:01.454284+00:00
-- url     : https://prove2.me/submissions/75d6d53e-409a-4a62-a275-3e4b23138aca

import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
import Theorems.hex_2d.hex_5d.Thm_SquareMaximality_Multigraph_LabeledMultigraph_ends_kirchhoffSource_kirchhoffTarget
import Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
import Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
import Theorems.hex_7e.hex_1d.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMultiplicity_of_ne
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
import Theorems.hex_8a.hex_0b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_offDiagonal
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
private theorem kirchhoffIncidence_mul_apply_of_ne
    {u v : V} (huv : u ≠ v) (e : E) :
    G.kirchhoffIncidence u e * G.kirchhoffIncidence v e =
      G.kirchhoffLinkSignedIndicator e u v := by
  have hlink : G.IsLink e u v ↔
      (G.kirchhoffSource e = u ∧ G.kirchhoffTarget e = v) ∨
        (G.kirchhoffSource e = v ∧ G.kirchhoffTarget e = u) := by
    rw [IsLink, G.ends_kirchhoffSource_kirchhoffTarget, Sym2.eq_iff]
  simp only [kirchhoffIncidence, kirchhoffLinkSignedIndicator, hlink]
  by_cases hus : u = G.kirchhoffSource e <;>
    by_cases hut : u = G.kirchhoffTarget e <;>
    by_cases hvs : v = G.kirchhoffSource e <;>
    by_cases hvt : v = G.kirchhoffTarget e <;>
    simp_all [eq_comm]
private theorem kirchhoffIncidenceGram_offDiagonal
    [Fintype E] [Finite V] {u v : V} (huv : u ≠ v) :
    (G.kirchhoffIncidence * G.kirchhoffIncidenceᵀ) u v =
      -(G.adjacencyMultiplicity u v : ℤ) := by
  classical
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, kirchhoffIncidence_mul_apply_of_ne G huv]
  simp only [kirchhoffLinkSignedIndicator]
  rw [G.adjacencyMultiplicity_of_ne huv, edgeMultiplicity,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const,
    smul_neg, add_zero]
  rw [nsmul_eq_mul]
  norm_num
private theorem kirchhoffIncidenceGram_row_sum
    [Fintype V] [Fintype E] (u : V) :
    ∑ v, (G.kirchhoffIncidence * G.kirchhoffIncidenceᵀ) u v = 0 := by
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _he
  rw [← Finset.mul_sum]
  simp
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
theorem _root_.solution [Fintype V] [Fintype E] :
    G.kirchhoffIncidence * G.kirchhoffIncidenceᵀ = G.laplacian ℤ := by
  ext u v
  by_cases huv : u = v
  · subst v
    have hrow := kirchhoffIncidenceGram_row_sum G u
    rw [← Finset.univ.add_sum_erase _ (Finset.mem_univ u)] at hrow
    have hoff :
        ∑ x ∈ Finset.univ.erase u,
            (G.kirchhoffIncidence * G.kirchhoffIncidenceᵀ) u x =
          -(G.degree u : ℤ) := by
      calc
        (∑ x ∈ Finset.univ.erase u,
            (G.kirchhoffIncidence * G.kirchhoffIncidenceᵀ) u x) =
            ∑ x ∈ Finset.univ.erase u,
              -(G.adjacencyMultiplicity u x : ℤ) := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [kirchhoffIncidenceGram_offDiagonal G]
                exact Ne.symm (Finset.mem_erase.mp hx).1
        _ = -∑ x ∈ Finset.univ.erase u,
              (G.adjacencyMultiplicity u x : ℤ) := by
                rw [Finset.sum_neg_distrib]
        _ = -(G.degree u : ℤ) := by
          simp only [degree]
          push_cast
          rw [← Finset.univ.add_sum_erase _ (Finset.mem_univ u)]
          simp
    rw [hoff] at hrow
    rw [G.laplacian_diagonal]
    omega
  · rw [kirchhoffIncidenceGram_offDiagonal G huv,
      G.laplacian_offDiagonal ℤ huv]
end SquareMaximality.Multigraph.LabeledMultigraph

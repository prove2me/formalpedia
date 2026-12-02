-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.selectedIncidenceMinor_det_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:06:56.726607+00:00
-- url     : https://prove2.me/submissions/aa85b18e-4e6d-4a36-bb75-bd9257b41cfb

import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
import Theorems.hex_2d.hex_5d.Thm_SquareMaximality_Multigraph_LabeledMultigraph_ends_kirchhoffSource_kirchhoffTarget
import Theorems.hex_e0.hex_ee.Thm_SquareMaximality_Multigraph_LabeledMultigraph_extendAwayByZero_root
import Theorems.hex_7e.hex_b6.Thm_SquareMaximality_Multigraph_LabeledMultigraph_extendAwayByZero_apply
import Theorems.hex_9a.hex_f7.Thm_SquareMaximality_Multigraph_LabeledMultigraph_selectedIncidenceMinor_det_sq_of_isSpanningTree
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
private theorem selectedIncidenceMinor_det_eq_zero_of_loop
    [Fintype V] (root : V) (F : Finset E)
    (hcard : F.card + 1 = Fintype.card V)
    {e : E} (he : e ∈ F) (hloop : G.IsLoop e) :
    (G.selectedIncidenceMinor root F hcard).det = 0 := by
  let M := G.selectedIncidenceMinor root F hcard
  let j : AwayFrom root :=
    (G.awayEquivSelectedEdge root F hcard).symm ⟨e, he⟩
  have hj : (G.awayEquivSelectedEdge root F hcard j).1 = e := by
    exact congrArg Subtype.val
      ((G.awayEquivSelectedEdge root F hcard).apply_symm_apply ⟨e, he⟩)
  have hst : G.kirchhoffSource e = G.kirchhoffTarget e := by
    change (G.ends e).IsDiag at hloop
    rw [G.ends_kirchhoffSource_kirchhoffTarget, Sym2.mk_isDiag_iff] at hloop
    exact hloop
  have hcol : M.col j = 0 := by
    funext v
    simp [M, selectedIncidenceMinor, hj, kirchhoffIncidence, hst]
  have hvec : (Pi.single j (1 : ℤ) : AwayFrom root → ℤ) ≠ 0 := by
    intro hzero
    have := congrFun hzero j
    simp at this
  apply (Matrix.exists_mulVec_eq_zero_iff).mp
  refine ⟨Pi.single j 1, hvec, ?_⟩
  rw [Matrix.mulVec_single_one, hcol]
private theorem selectedIncidenceMinor_det_eq_zero_of_not_connected
    [Fintype V] (root : V) (F : Finset E)
    (hcard : F.card + 1 = Fintype.card V)
    (hconn : ¬(G.simpleGraphOn (F : Set E)).Connected) :
    (G.selectedIncidenceMinor root F hcard).det = 0 := by
  classical
  let K := G.simpleGraphOn (F : Set E)
  have hnotUniversal : ¬(∃ v, ∀ w, K.Reachable v w) := by
    exact fun h => hconn ((SimpleGraph.connected_iff_exists_forall_reachable K).mpr h)
  push Not at hnotUniversal
  obtain ⟨v, hvroot⟩ := hnotUniversal root
  have hvr : v ≠ root := by
    intro h
    subst v
    exact hvroot SimpleGraph.Reachable.rfl
  let x : AwayFrom root → ℤ := fun w => if K.Reachable v w.1 then 1 else 0
  have hxne : x ≠ 0 := by
    intro hx
    have hz := congrFun hx (⟨v, hvr⟩ : AwayFrom root)
    simp [x] at hz
  have hext (w : V) :
      G.extendAwayByZero root x w = if K.Reachable v w then 1 else 0 := by
    by_cases hw : w = root
    · subst w
      have hvroot' : ¬K.Reachable v root := fun h => hvroot h.symm
      simp [hvroot']
    · simp [extendAwayByZero, x, hw]
  have hxker : (G.selectedIncidenceMinor root F hcard)ᵀ *ᵥ x = 0 := by
    funext i
    rw [selectedIncidenceMinor_transpose_mulVec_apply G]
    let e := (G.awayEquivSelectedEdge root F hcard i).1
    have he : e ∈ F := (G.awayEquivSelectedEdge root F hcard i).2
    rw [hext, hext]
    by_cases hst : G.kirchhoffSource e = G.kirchhoffTarget e
    · change
        (if K.Reachable v (G.kirchhoffSource e) then 1 else 0) -
            (if K.Reachable v (G.kirchhoffTarget e) then 1 else 0) = 0
      rw [hst, sub_self]
    · have hadj : K.Adj (G.kirchhoffSource e) (G.kirchhoffTarget e) := by
        refine ⟨hst, e, he, ?_⟩
        exact G.ends_kirchhoffSource_kirchhoffTarget e
      have hreach :
          K.Reachable v (G.kirchhoffSource e) ↔
            K.Reachable v (G.kirchhoffTarget e) := by
        constructor
        · exact fun h => h.trans hadj.reachable
        · exact fun h => h.trans hadj.symm.reachable
      simp only [Pi.zero_apply]
      rw [if_congr hreach rfl rfl, sub_self]
  have hdetT : (G.selectedIncidenceMinor root F hcard)ᵀ.det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff).mp ⟨x, hxne, hxker⟩
  simpa [Matrix.det_transpose] using hdetT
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
    (hcard : F.card + 1 = Fintype.card V) :
    (G.selectedIncidenceMinor root F hcard).det ^ 2 =
      if G.IsSpanningTree F then 1 else 0 := by
  by_cases hF : G.IsSpanningTree F
  · have hcardEq : hF.card_edges_add_one = hcard := Subsingleton.elim _ _
    subst hcardEq
    simp only [hF, if_true]
    exact G.selectedIncidenceMinor_det_sq_of_isSpanningTree root F hF
  · rw [if_neg hF]
    have hfail : (∃ e ∈ F, G.IsLoop e) ∨
        ¬(G.simpleGraphOn (F : Set E)).Connected := by
      by_contra h
      push Not at h
      exact hF ⟨h.1, h.2, hcard⟩
    rcases hfail with ⟨e, he, hloop⟩ | hconn
    · rw [G.selectedIncidenceMinor_det_eq_zero_of_loop root F hcard he hloop]
      norm_num
    · rw [G.selectedIncidenceMinor_det_eq_zero_of_not_connected root F hcard hconn]
      norm_num
end SquareMaximality.Multigraph.LabeledMultigraph

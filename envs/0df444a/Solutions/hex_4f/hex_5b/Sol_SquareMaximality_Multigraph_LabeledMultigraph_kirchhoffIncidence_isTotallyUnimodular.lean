-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.kirchhoffIncidence_isTotallyUnimodular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:01:05.162049+00:00
-- url     : https://prove2.me/submissions/fdec6a9c-72b9-4b04-94ed-57772d3b9be0

import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
import Theorems.hex_1d.hex_87.Thm_SquareMaximality_Multigraph_LabeledMultigraph_eq_source_or_eq_target_of_kirchhoffIncidence_ne_zero
import Theorems.hex_0a.hex_61.Thm_SquareMaximality_Multigraph_LabeledMultigraph_kirchhoffIncidence_mem_sign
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
private theorem submatrix_column_sum_eq_zero_of_two_nonzero
    {k : ℕ} (f : Fin k → V) (hf : Function.Injective f)
    (g : Fin k → E) (j i₁ i₂ : Fin k) (hi : i₁ ≠ i₂)
    (h₁ : G.kirchhoffIncidence (f i₁) (g j) ≠ 0)
    (h₂ : G.kirchhoffIncidence (f i₂) (g j) ≠ 0) :
    ∑ i, G.kirchhoffIncidence (f i) (g j) = 0 := by
  let s := G.kirchhoffSource (g j)
  let t := G.kirchhoffTarget (g j)
  have hends₁ : f i₁ = s ∨ f i₁ = t :=
    G.eq_source_or_eq_target_of_kirchhoffIncidence_ne_zero h₁
  have hends₂ : f i₂ = s ∨ f i₂ = t :=
    G.eq_source_or_eq_target_of_kirchhoffIncidence_ne_zero h₂
  have hfi : f i₁ ≠ f i₂ := fun h => hi (hf h)
  obtain ⟨iS, hiS, iT, hiT⟩ :
      ∃ iS, f iS = s ∧ ∃ iT, f iT = t := by
    rcases hends₁ with h₁s | h₁t <;>
      rcases hends₂ with h₂s | h₂t
    · exact (hfi (h₁s.trans h₂s.symm)).elim
    · exact ⟨i₁, h₁s, i₂, h₂t⟩
    · exact ⟨i₂, h₂s, i₁, h₁t⟩
    · exact (hfi (h₁t.trans h₂t.symm)).elim
  have hsumS : (∑ i, if f i = s then (1 : ℤ) else 0) = 1 := by
    calc
      (∑ i, if f i = s then (1 : ℤ) else 0) =
          (if f iS = s then 1 else 0) := by
        apply Fintype.sum_eq_single iS
        intro i hne
        rw [if_neg]
        exact fun h => hne (hf (h.trans hiS.symm))
      _ = 1 := by simp [hiS]
  have hsumT : (∑ i, if f i = t then (1 : ℤ) else 0) = 1 := by
    calc
      (∑ i, if f i = t then (1 : ℤ) else 0) =
          (if f iT = t then 1 else 0) := by
        apply Fintype.sum_eq_single iT
        intro i hne
        rw [if_neg]
        exact fun h => hne (hf (h.trans hiT.symm))
      _ = 1 := by simp [hiT]
  simp only [kirchhoffIncidence, Finset.sum_sub_distrib]
  change (∑ i, if f i = s then (1 : ℤ) else 0) -
      (∑ i, if f i = t then (1 : ℤ) else 0) = 0
  rw [hsumS, hsumT, sub_self]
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
theorem _root_.solution :
    G.kirchhoffIncidence.IsTotallyUnimodular := by
  intro k f g hf hg
  induction k with
  | zero =>
      refine ⟨1, ?_⟩
      simp
  | succ k ih =>
      let M : Matrix (Fin k.succ) (Fin k.succ) ℤ :=
        G.kirchhoffIncidence.submatrix f g
      by_cases hsparse : ∃ j : Fin k.succ,
          ∀ i₁ i₂ : Fin k.succ, M i₁ j ≠ 0 → M i₂ j ≠ 0 → i₁ = i₂
      · obtain ⟨j, hj⟩ := hsparse
        by_cases hnonzero : ∃ i : Fin k.succ, M i j ≠ 0
        · obtain ⟨i, hi⟩ := hnonzero
          have hminor := ih (f ∘ i.succAbove) (g ∘ j.succAbove)
            (hf.comp i.succAbove_right_injective)
            (hg.comp j.succAbove_right_injective)
          rw [show (G.kirchhoffIncidence.submatrix
              (f ∘ i.succAbove) (g ∘ j.succAbove)) =
              M.submatrix i.succAbove j.succAbove by
                ext a b
                rfl] at hminor
          rw [Matrix.det_succ_column M j, Fintype.sum_eq_single i]
          · change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
            refine mul_mem (mul_mem ?_ ?_) hminor
            · apply pow_mem
              exact ⟨-1, by simp⟩
            · exact G.kirchhoffIncidence_mem_sign (f i) (g j)
          · intro i' hne
            have hzero : M i' j = 0 := by
              by_contra hi'
              exact hne (hj i' i hi' hi)
            simp [hzero]
        · push Not at hnonzero
          refine ⟨0, ?_⟩
          symm
          rw [Matrix.det_succ_column M j]
          apply Finset.sum_eq_zero
          intro i _hi
          simp [hnonzero i]
      · push Not at hsparse
        have hcol (j : Fin k.succ) : ∑ i, M i j = 0 := by
          obtain ⟨i₁, i₂, h₁, h₂, hi⟩ := hsparse j
          exact submatrix_column_sum_eq_zero_of_two_nonzero
            G f hf g j i₁ i₂ hi h₁ h₂
        have hrowsum : (∑ i, M i) = 0 := by
          funext j
          erw [Finset.sum_apply]
          exact hcol j
        have hupdate := Matrix.det_updateRow_sum M (0 : Fin k.succ)
          (fun _ => (1 : ℤ))
        simp only [one_smul] at hupdate
        rw [hrowsum] at hupdate
        have hzero : (M.updateRow (0 : Fin k.succ) 0).det = 0 := by
          simpa using Matrix.det_updateRow_smul M (0 : Fin k.succ)
            (0 : ℤ) (0 : Fin k.succ → ℤ)
        refine ⟨0, ?_⟩
        exact (hupdate.symm.trans hzero).symm
end SquareMaximality.Multigraph.LabeledMultigraph

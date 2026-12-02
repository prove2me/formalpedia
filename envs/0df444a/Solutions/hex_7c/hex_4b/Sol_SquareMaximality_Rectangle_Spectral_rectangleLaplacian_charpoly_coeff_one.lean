-- Prove2me | solution 1 for SquareMaximality.Rectangle.Spectral.rectangleLaplacian_charpoly_coeff_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:09:29.406663+00:00
-- url     : https://prove2.me/submissions/df198cef-12b2-419f-aa50-71cb3672aadc

import Definitions.hex_6e.hex_f1.Def_SquareMaximality_Rectangle_ProductInputs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Theorems.hex_cd.hex_97.Thm_SquareMaximality_Rectangle_Spectral_pathCosineBasis_apply
import Theorems.hex_e5.hex_9d.Thm_SquareMaximality_Rectangle_Spectral_rectangleCosineBasis_apply
import Theorems.hex_5f.hex_d5.Thm_SquareMaximality_Rectangle_Spectral_rectangleLaplacian_charpoly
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
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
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
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


attribute [local simp] SquareMaximality.Rectangle.Spectral.pathCosineBasis_apply
attribute [local simp] SquareMaximality.Rectangle.Spectral.rectangleCosineBasis_apply
section
set_option autoImplicit false
namespace SquareMaximality.Rectangle.Spectral
open SimpleGraph
open Product
open Module
open scoped Matrix TensorProduct
noncomputable section
@[simp] private theorem rectangleTensorEquiv_tmul (a t : ℕ)
    (f : Fin a → ℝ) (g : Fin t → ℝ) (p : Fin a × Fin t) :
    rectangleTensorEquiv a t (f ⊗ₜ[ℝ] g) p = f p.1 * g p.2 := by
  simp [rectangleTensorEquiv, uncurryLinearEquiv, mul_comm]
private theorem coeff_one_prod_X_sub_C {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι) (μ : ι → ℝ) (hz : μ z = 0) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (μ i))).coeff 1 =
      (-1 : ℝ) ^ (Fintype.card ι - 1) * ∏ i ∈ Finset.univ.erase z, μ i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z), hz]
  simp only [map_zero, sub_zero, Polynomial.coeff_X_mul]
  rw [Polynomial.coeff_zero_prod]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero,
    Polynomial.coeff_C_zero, zero_sub]
  rw [Finset.prod_neg]
  simp [Finset.card_erase_of_mem]
private theorem prod_erase_eq_prod_ite {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoid M] (z : ι) (f : ι → M) :
    (∏ i ∈ Finset.univ.erase z, f i) = ∏ i : ι, if i = z then 1 else f i := by
  rw [Fintype.prod_eq_prod_compl_mul z]
  simp only [if_pos, mul_one]
  apply Finset.prod_congr
  · ext i
    simp
  · intro i hi
    simp only [Finset.mem_compl, Finset.mem_singleton] at hi
    simp [hi]
private theorem prod_nonzero_rectangleEigenvalues {a t : ℕ}
    (ha : 0 < a) (ht : 0 < t) :
    (∏ jk ∈ Finset.univ.erase (ProductInputs.cornerRoot a t ha ht),
        eigenvalue a t jk.1 jk.2) =
      zeroRowProduct t * ∏ j ∈ Finset.Ico 1 a, eigenRowProduct a t j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  let za : Fin (n + 1) := 0
  let zt : Fin (m + 1) := 0
  change
    (∏ jk ∈ Finset.univ.erase (za, zt),
        eigenvalue (n + 1) (m + 1) jk.1 jk.2) = _
  rw [prod_erase_eq_prod_ite, Fintype.prod_prod_type]
  rw [Fin.prod_univ_succ]
  simp only [Prod.mk.injEq, Fin.succ_ne_zero, false_and, if_false, za, zt,
    Fin.val_zero, true_and]
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.succ_ne_zero, if_false, if_true, one_mul]
  have hzero :
      (∏ k : Fin m,
          eigenvalue (n + 1) (m + 1) 0 k.succ) = zeroRowProduct (m + 1) := by
    rw [zeroRowProduct]
    simp only [Nat.add_sub_cancel]
    have hfin := Fin.prod_univ_eq_prod_range
      (fun k => eigenvalue (n + 1) (m + 1) 0 (k + 1)) m
    rw [show (∏ k : Fin m, eigenvalue (n + 1) (m + 1) 0 k.succ) =
        ∏ k ∈ Finset.range m, eigenvalue (n + 1) (m + 1) 0 (k + 1) by
      simpa only [Fin.val_succ] using hfin]
    apply Finset.prod_congr rfl
    intro k hk
    simp only [eigenvalue, Nat.cast_zero, zero_div, mul_zero, Real.cos_zero,
      Nat.cast_add, Nat.cast_one]
    ring_nf
  have hrows :
      (∏ j : Fin n, ∏ k : Fin (m + 1),
          eigenvalue (n + 1) (m + 1) j.succ k) =
        ∏ j ∈ Finset.Ico 1 (n + 1), eigenRowProduct (n + 1) (m + 1) j := by
    calc
      (∏ j : Fin n, ∏ k : Fin (m + 1),
          eigenvalue (n + 1) (m + 1) j.succ k) =
          ∏ j : Fin n, eigenRowProduct (n + 1) (m + 1) (j + 1) := by
            apply Fintype.prod_congr
            intro j
            rw [eigenRowProduct]
            simpa only [Fin.val_succ] using Fin.prod_univ_eq_prod_range
              (fun k => eigenvalue (n + 1) (m + 1) (j + 1) k) (m + 1)
      _ = ∏ j ∈ Finset.range n,
          eigenRowProduct (n + 1) (m + 1) (j + 1) := by
            simpa only using Fin.prod_univ_eq_prod_range
              (fun j => eigenRowProduct (n + 1) (m + 1) (j + 1)) n
      _ = ∏ j ∈ Finset.Ico 1 (n + 1),
          eigenRowProduct (n + 1) (m + 1) j := by
            rw [Finset.prod_Ico_eq_prod_range]
            simp [Nat.add_comm]
  rw [hzero, hrows]
end
end SquareMaximality.Rectangle.Spectral
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Spectral
open SimpleGraph
open Product
open Module
open scoped Matrix TensorProduct
noncomputable section
attribute [local instance] SquareMaximality.Rectangle.Spectral.pathAdjDecidable
attribute [local instance] SquareMaximality.Rectangle.Spectral.rectangleAdjDecidable
namespace SquareMaximality.Rectangle.Spectral
theorem _root_.solution {a t : ℕ}
    (ha : 0 < a) (ht : 0 < t) :
    ((pathGraph a □ pathGraph t).lapMatrix ℝ).charpoly.coeff 1 =
      (-1 : ℝ) ^ (a * t - 1) *
        (zeroRowProduct t * ∏ j ∈ Finset.Ico 1 a, eigenRowProduct a t j) := by
  rw [rectangleLaplacian_charpoly ha ht,
    coeff_one_prod_X_sub_C (ProductInputs.cornerRoot a t ha ht)
      (fun jk : Fin a × Fin t => eigenvalue a t jk.1 jk.2)]
  · rw [prod_nonzero_rectangleEigenvalues ha ht]
    simp only [Fintype.card_prod, Fintype.card_fin]
  · simp [ProductInputs.cornerRoot, eigenvalue]
    norm_num
end SquareMaximality.Rectangle.Spectral

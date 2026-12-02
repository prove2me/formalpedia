-- Prove2me | solution 1 for SquareMaximality.Rectangle.Spectral.rectangleLaplacian_charpoly_coeff_one_eq_tau
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:06:05.835153+00:00
-- url     : https://prove2.me/submissions/78570499-c853-40dc-8f83-a2dfeb9ea120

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
attribute [local instance] SquareMaximality.Rectangle.Spectral.pathAdjDecidable
attribute [local instance] SquareMaximality.Rectangle.Spectral.rectangleAdjDecidable
@[simp] private theorem rectangleTensorEquiv_tmul (a t : ℕ)
    (f : Fin a → ℝ) (g : Fin t → ℝ) (p : Fin a × Fin t) :
    rectangleTensorEquiv a t (f ⊗ₜ[ℝ] g) p = f p.1 * g p.2 := by
  simp [rectangleTensorEquiv, uncurryLinearEquiv, mul_comm]
private theorem map_lapMatrix_int_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Int.castRingHom ℝ).mapMatrix (G.lapMatrix ℤ) = G.lapMatrix ℝ := by
  ext i j
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply]
private theorem map_rectangleReducedLapMatrix (a t : ℕ) (root : Fin a × Fin t) :
    (Int.castRingHom ℝ).mapMatrix (rectangleReducedLapMatrix a t root) =
      ((pathGraph a □ pathGraph t).lapMatrix ℝ).submatrix
        (Subtype.val : {v : Fin a × Fin t // v ≠ root} → Fin a × Fin t)
        (Subtype.val : {v : Fin a × Fin t // v ≠ root} → Fin a × Fin t) := by
  classical
  ext u v
  have hmap := congrArg
    (fun M : Matrix (Fin a × Fin t) (Fin a × Fin t) ℝ => M u.1 v.1)
    (map_lapMatrix_int_real (pathGraph a □ pathGraph t))
  simpa [rectangleReducedLapMatrix, reducedLapMatrix, RingHom.mapMatrix_apply,
    Matrix.map_apply] using hmap
private theorem det_rectangleReducedLapMatrix_cast (a t : ℕ)
    (root : Fin a × Fin t) :
    (((rectangleReducedLapMatrix a t root).det : ℤ) : ℝ) =
      (((pathGraph a □ pathGraph t).lapMatrix ℝ).submatrix
        (Subtype.val : {v : Fin a × Fin t // v ≠ root} → Fin a × Fin t)
        (Subtype.val : {v : Fin a × Fin t // v ≠ root} → Fin a × Fin t)).det := by
  calc
    (((rectangleReducedLapMatrix a t root).det : ℤ) : ℝ) =
        ((Int.castRingHom ℝ).mapMatrix (rectangleReducedLapMatrix a t root)).det :=
      RingHom.map_det (Int.castRingHom ℝ) _
    _ = _ := by rw [map_rectangleReducedLapMatrix]
private theorem principalMinor_eq_tauRect
    (hMatrixTree : RectangleCofactorInput) {a t : ℕ}
    (ha : 0 < a) (ht : 0 < t)
    (s : Finset (Fin a × Fin t))
    (hs : s ∈ Finset.univ.powersetCard (a * t - 1)) :
    (((pathGraph a □ pathGraph t).lapMatrix ℝ).submatrix
      (Subtype.val : s → Fin a × Fin t)
      (Subtype.val : s → Fin a × Fin t)).det = (tauRect a t : ℝ) := by
  classical
  have hsdata := Finset.mem_powersetCard.mp hs
  have hscard : s.card = a * t - 1 := hsdata.2
  have hNpos : 0 < a * t := Nat.mul_pos ha ht
  have hcardlt : s.card < (Finset.univ : Finset (Fin a × Fin t)).card := by
    simp only [hscard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨root, _hrootUniv, hroot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hcardlt
  have hs_eq : s = (Finset.univ : Finset (Fin a × Fin t)).erase root := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact fun hvr => hroot (hvr ▸ hv)
    · simp [Finset.card_erase_of_mem, hscard]
  let e : s ≃ {v : Fin a × Fin t // v ≠ root} :=
    (Equiv.refl (Fin a × Fin t)).subtypeEquiv (fun v => by simp [hs_eq])
  let reducedReal :=
    ((pathGraph a □ pathGraph t).lapMatrix ℝ).submatrix
      (Subtype.val : {v : Fin a × Fin t // v ≠ root} → Fin a × Fin t)
      (Subtype.val : {v : Fin a × Fin t // v ≠ root} → Fin a × Fin t)
  have hreindex :
      ((pathGraph a □ pathGraph t).lapMatrix ℝ).submatrix
          (Subtype.val : s → Fin a × Fin t)
          (Subtype.val : s → Fin a × Fin t) =
        reducedReal.submatrix e e := by
    ext u v
    rfl
  calc
    (((pathGraph a □ pathGraph t).lapMatrix ℝ).submatrix
        (Subtype.val : s → Fin a × Fin t)
        (Subtype.val : s → Fin a × Fin t)).det =
        (reducedReal.submatrix e e).det := by rw [hreindex]
    _ = reducedReal.det := Matrix.det_submatrix_equiv_self e reducedReal
    _ = (((rectangleReducedLapMatrix a t root).det : ℤ) : ℝ) := by
      symm
      exact det_rectangleReducedLapMatrix_cast a t root
    _ = (tauRect a t : ℝ) := by
      exact_mod_cast (hMatrixTree a t ha ht root).symm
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
theorem _root_.solution
    (hMatrixTree : RectangleCofactorInput) {a t : ℕ}
    (ha : 0 < a) (ht : 0 < t) :
    ((pathGraph a □ pathGraph t).lapMatrix ℝ).charpoly.coeff 1 =
      (-1 : ℝ) ^ (a * t - 1) * ((a * t : ℕ) : ℝ) * (tauRect a t : ℝ) := by
  classical
  let L := (pathGraph a □ pathGraph t).lapMatrix ℝ
  let k := a * t - 1
  have hNpos : 0 < a * t := Nat.mul_pos ha ht
  have hk : k ≤ Fintype.card (Fin a × Fin t) := by
    simp only [k, Fintype.card_prod, Fintype.card_fin]
    omega
  have hcoeff := Matrix.charpoly_coeff_eq_sum_minors L k hk
  have hindex : Fintype.card (Fin a × Fin t) - k = 1 := by
    simp only [k, Fintype.card_prod, Fintype.card_fin]
    omega
  have hchoose : Nat.choose (a * t) (a * t - 1) = a * t := by
    rw [← Nat.choose_symm (Nat.sub_le (a * t) 1)]
    have hsub : a * t - (a * t - 1) = 1 := by omega
    rw [hsub, Nat.choose_one_right]
  have hsum :
      (∑ s ∈ Finset.univ.powersetCard k,
          (L.submatrix (Subtype.val : s → Fin a × Fin t)
            (Subtype.val : s → Fin a × Fin t)).det) =
        ((a * t : ℕ) : ℝ) * (tauRect a t : ℝ) := by
    calc
      (∑ s ∈ Finset.univ.powersetCard k,
          (L.submatrix (Subtype.val : s → Fin a × Fin t)
            (Subtype.val : s → Fin a × Fin t)).det) =
          ∑ _s ∈ Finset.univ.powersetCard k, (tauRect a t : ℝ) := by
            apply Finset.sum_congr rfl
            intro s hs
            exact principalMinor_eq_tauRect hMatrixTree ha ht s (by simpa [k] using hs)
      _ = ((a * t : ℕ) : ℝ) * (tauRect a t : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        rw [show k = a * t - 1 from rfl, hchoose]
  rw [hindex, hsum] at hcoeff
  simpa only [L, k, mul_assoc] using hcoeff
end SquareMaximality.Rectangle.Spectral

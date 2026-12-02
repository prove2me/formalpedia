-- Prove2me | solution 1 for SquareMaximality.Rectangle.Product.log_rectangularSpectralProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:06:12.789674+00:00
-- url     : https://prove2.me/submissions/c105b596-4f8a-4cdf-b930-3229d58d16a2

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
import Theorems.hex_33.hex_ef.Thm_SquareMaximality_Rectangle_Product_eigenRowProduct_pos
import Theorems.hex_57.hex_7d.Thm_SquareMaximality_Rectangle_Product_log_eigenRowProduct
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
namespace SquareMaximality.Rectangle.Product
theorem _root_.solution {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    Real.log (rectangularSpectralProduct a t) =
      Concrete.logProduct spectralBase a t := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hinv : (a : ℝ)⁻¹ ≠ 0 := ne_of_gt (inv_pos.mpr haR)
  have hprod : (∏ j ∈ Finset.Ico 1 a, eigenRowProduct a t j) ≠ 0 := by
    exact ne_of_gt (Finset.prod_pos fun j hj => eigenRowProduct_pos ha ht hj)
  have hlogprod :
      Real.log (∏ j ∈ Finset.Ico 1 a, eigenRowProduct a t j) =
        ∑ j ∈ Finset.Ico 1 a, Real.log (eigenRowProduct a t j) := by
    rw [Real.log_prod]
    intro j hj
    exact ne_of_gt (eigenRowProduct_pos ha ht hj)
  have hrowsum :
      (∑ j ∈ Finset.Ico 1 a, Real.log (eigenRowProduct a t j)) =
        ∑ j ∈ Finset.Ico 1 a,
          ((t : ℝ) * kernel ((j : ℝ) / (a : ℝ)) +
            Real.log (1 - Real.exp
              (-2 * (t : ℝ) * kernel ((j : ℝ) / (a : ℝ)))) +
            Real.log (Real.tanh
              (kernel ((j : ℝ) / (a : ℝ)) / 2))) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact log_eigenRowProduct ha ht hj
  rw [rectangularSpectralProduct, Real.log_mul hinv hprod, hlogprod, hrowsum]
  simp only [Finset.sum_add_distrib]
  simp only [Concrete.logProduct, spectralBase, Concrete.C,
    Concrete.residualPotential]
  rw [Finset.mul_sum]
  ring
end SquareMaximality.Rectangle.Product

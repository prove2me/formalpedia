-- Prove2me | solution 1 for SquareMaximality.Rectangle.Product.log_eigenRowProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:05:15.319598+00:00
-- url     : https://prove2.me/submissions/97cdc450-6406-4290-86ed-c7c75858a55c

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
import Theorems.hex_2a.hex_ec.Thm_SquareMaximality_Rectangle_Product_kernel_pos_of_mem_Ico
import Theorems.hex_47.hex_8a.Thm_SquareMaximality_Rectangle_Product_two_mul_sinh_eq_exp_mul_correction
import Theorems.hex_c0.hex_ab.Thm_SquareMaximality_Rectangle_Product_eigenRowProduct_eq_hyperbolic
import Theorems.hex_bc.hex_42.Thm_SquareMaximality_Rectangle_Product_tanh_half_pos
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
theorem _root_.solution {a t j : ℕ} (ha : 0 < a) (ht : 0 < t)
    (hj : j ∈ Finset.Ico 1 a) :
    Real.log (eigenRowProduct a t j) =
      (t : ℝ) * kernel ((j : ℝ) / (a : ℝ)) +
        Real.log (1 - Real.exp
          (-2 * (t : ℝ) * kernel ((j : ℝ) / (a : ℝ)))) +
        Real.log (Real.tanh
          (kernel ((j : ℝ) / (a : ℝ)) / 2)) := by
  let z := kernel ((j : ℝ) / (a : ℝ))
  let w := (t : ℝ) * z
  have hz : 0 < z := kernel_pos_of_mem_Ico ha hj
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hw : 0 < w := mul_pos htR hz
  have hcorr : 0 < 1 - Real.exp (-2 * w) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  have hsinh : 2 * Real.sinh w ≠ 0 := by
    exact ne_of_gt (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hw))
  have htanh : Real.tanh (z / 2) ≠ 0 := ne_of_gt (tanh_half_pos hz)
  rw [eigenRowProduct_eq_hyperbolic ht]
  change Real.log ((2 * Real.sinh w) * Real.tanh (z / 2)) = _
  rw [Real.log_mul hsinh htanh,
    two_mul_sinh_eq_exp_mul_correction,
    Real.log_mul (ne_of_gt (Real.exp_pos w)) (ne_of_gt hcorr),
    Real.log_exp]
  simp only [w, z]
  congr 3
  ring_nf
end SquareMaximality.Rectangle.Product

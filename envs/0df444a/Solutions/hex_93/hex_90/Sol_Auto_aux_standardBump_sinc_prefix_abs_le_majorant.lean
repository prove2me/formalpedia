-- Prove2me | solution 1 for Auto.aux_standardBump_sinc_prefix_abs_le_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:48:45.763528+00:00
-- url     : https://prove2.me/submissions/485c9056-480a-4505-8715-88375a250c8f

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d9.hex_80.Thm_Auto_aux_standardBump_sinc_factor_abs_le_majorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (r : ℕ) (x : ℝ) :
    |∏ i ∈ Finset.range r,
      Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i)| ≤
      (2 : ℝ) ^ (r * (r - 1) / 2 + 2 * r) * (1 + |x|)⁻¹ ^ r := by
  have hcoeff : (∏ i ∈ Finset.range r, (2 : ℝ) ^ (i + 2)) =
      (2 : ℝ) ^ (r * (r - 1) / 2 + 2 * r) := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_range_id]
    simp
    ring
  rw [Finset.abs_prod]
  calc
    (∏ i ∈ Finset.range r,
        |Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i)|) ≤
      ∏ i ∈ Finset.range r,
        ((2 : ℝ) ^ (i + 2) * (1 + |x|)⁻¹) := by
      apply Finset.prod_le_prod
      · intro i hi
        exact abs_nonneg _
      · intro i hi
        exact aux_standardBump_sinc_factor_abs_le_majorant i x
    _ = (2 : ℝ) ^ (r * (r - 1) / 2 + 2 * r) * (1 + |x|)⁻¹ ^ r := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hcoeff]
end Auto

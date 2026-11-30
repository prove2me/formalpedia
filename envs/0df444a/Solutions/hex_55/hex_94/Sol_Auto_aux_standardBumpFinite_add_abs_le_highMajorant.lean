-- Prove2me | solution 1 for Auto.aux_standardBumpFinite_add_abs_le_highMajorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:57:05.530469+00:00
-- url     : https://prove2.me/submissions/2311af3d-e4ab-4ad8-8690-0257815c3314

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b4.hex_a8.Thm_Auto_aux_standardBumpFinite_eq_sincProduct
public import Theorems.hex_d6.hex_0e.Thm_Auto_aux_standardBump_base_sinc_abs_le_majorant
public import Theorems.hex_93.hex_90.Thm_Auto_aux_standardBump_sinc_prefix_abs_le_majorant
public import Theorems.hex_5b.hex_e9.Thm_Auto_aux_standardBump_sinc_shifted_tail_abs_le_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (r l : ℕ) (x : ℝ) :
    |standardBumpFinite (r + l) x| ≤
      3 * (2 : ℝ) ^ (r * (r - 1) / 2 + 2 * r) * (1 + |x|)⁻¹ ^ (r + 1) := by
  rw [aux_standardBumpFinite_eq_sincProduct, Finset.prod_range_add]
  rw [abs_mul, abs_mul]
  have hbase := aux_standardBump_base_sinc_abs_le_majorant x
  have hprefix := aux_standardBump_sinc_prefix_abs_le_majorant r x
  have htail := aux_standardBump_sinc_shifted_tail_abs_le_one r l x
  have htail' :
      abs (∏ x_1 ∈ Finset.range l,
        Real.sinc (Real.pi / 4 * x * 2⁻¹ ^ (r + x_1))) ≤ 1 := by
    rw [Finset.abs_prod]
    exact htail
  have hinner :
      |∏ x_1 ∈ Finset.range r,
          Real.sinc (Real.pi / 4 * x * 2⁻¹ ^ x_1)| *
        |∏ x_1 ∈ Finset.range l,
          Real.sinc (Real.pi / 4 * x * 2⁻¹ ^ (r + x_1))| ≤
        ((2 : ℝ) ^ (r * (r - 1) / 2 + 2 * r) * (1 + |x|)⁻¹ ^ r) * 1 := by
    apply mul_le_mul hprefix htail'
    · exact abs_nonneg _
    · positivity
  calc
    |aux_intervalIndicatorFourier (3 / 4) x| *
          (|∏ x_1 ∈ Finset.range r,
              Real.sinc (Real.pi / 4 * x * 2⁻¹ ^ x_1)| *
            |∏ x_1 ∈ Finset.range l,
              Real.sinc (Real.pi / 4 * x * 2⁻¹ ^ (r + x_1))|) ≤
        (3 * (1 + |x|)⁻¹) *
          ((2 : ℝ) ^ (r * (r - 1) / 2 + 2 * r) * (1 + |x|)⁻¹ ^ r * 1) := by
      exact mul_le_mul hbase hinner
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
    _ = 3 * (2 : ℝ) ^ (r * (r - 1) / 2 + 2 * r) * (1 + |x|)⁻¹ ^ (r + 1) := by
      rw [show r + 1 = r.succ by omega, pow_succ]
      ring
end Auto

-- Prove2me | solution 1 for Auto.aux_N2_right_term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:11:22.365448+00:00
-- url     : https://prove2.me/submissions/0203c179-842e-4477-89bc-9f7f94858871

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_3f.hex_6c.Thm_Auto_aux_C_derivativeEstimateForG_le
public import Theorems.hex_9a.hex_e4.Thm_Auto_aux_atomicOne_extendMiddle_prod
public import Theorems.hex_76.hex_0f.Thm_Auto_aux_C_gaussianBumpDecay_two_four_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (x : Fin (OrderedFinpartition.atomic 1).length) :
    C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendMiddle x).length *
        (∏ j, C_gaussianBumpDecay
          (((OrderedFinpartition.atomic 1).extendMiddle x).partSize j) 4) ≤
      9 * 45600 := by
  have hderiv : C_derivativeEstimateForG 1 ≤ 9 := by
    calc
      C_derivativeEstimateForG 1 ≤ ((1 : ℕ).factorial : ℝ) * (3 : ℝ) ^ (1 + 1) :=
        aux_C_derivativeEstimateForG_le 1
      _ = 9 := by norm_num
  have hterm_eq :
      C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendMiddle x).length *
          (∏ j, C_gaussianBumpDecay
            (((OrderedFinpartition.atomic 1).extendMiddle x).partSize j) 4) =
        C_derivativeEstimateForG 1 * C_gaussianBumpDecay 2 4 := by
    rw [aux_atomicOne_extendMiddle_prod x]
    simp [OrderedFinpartition.extendMiddle_length, OrderedFinpartition.atomic_length]
  rw [hterm_eq, aux_C_gaussianBumpDecay_two_four_eq]
  exact mul_le_mul_of_nonneg_right hderiv (by norm_num)
end Auto

-- Prove2me | solution 1 for Auto.aux_N3_111_term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:16:32.372336+00:00
-- url     : https://prove2.me/submissions/cc0eb520-452d-40f8-8bc7-2785cb9c3099

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_52.hex_88.Thm_Auto_aux_C_derivativeEstimateForG_nonneg
public import Theorems.hex_c0.hex_ee.Thm_Auto_aux_N3_111_prod
public import Theorems.hex_5a.hex_29.Thm_Auto_aux_C_derivativeEstimateForG_three_le_fourHundredEightySix
public import Theorems.hex_e6.hex_d6.Thm_Auto_aux_N3_one_cube_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendLeft.extendLeft).length *
        (∏ j, C_gaussianBumpDecay
          ((OrderedFinpartition.atomic 1).extendLeft.extendLeft.partSize j) 5) ≤
      8463329722368000 := by
  calc
    C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendLeft.extendLeft).length *
        (∏ j, C_gaussianBumpDecay
          ((OrderedFinpartition.atomic 1).extendLeft.extendLeft.partSize j) 5) =
        C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendLeft.extendLeft).length *
          (C_gaussianBumpDecay 1 5 * C_gaussianBumpDecay 1 5 *
            C_gaussianBumpDecay 1 5) := by rw [aux_N3_111_prod]
    _ ≤ C_derivativeEstimateForG ((OrderedFinpartition.atomic 1).extendLeft.extendLeft).length *
          (25920 * 25920 * 25920) :=
      mul_le_mul_of_nonneg_left aux_N3_one_cube_bound
        (aux_C_derivativeEstimateForG_nonneg _)
    _ = C_derivativeEstimateForG 3 * (25920 * 25920 * 25920) := by
      simp [OrderedFinpartition.extendLeft_length, OrderedFinpartition.atomic_length]
    _ ≤ 486 * (25920 * 25920 * 25920) :=
      mul_le_mul_of_nonneg_right aux_C_derivativeEstimateForG_three_le_fourHundredEightySix
        (by norm_num)
    _ = 8463329722368000 := by norm_num
end Auto

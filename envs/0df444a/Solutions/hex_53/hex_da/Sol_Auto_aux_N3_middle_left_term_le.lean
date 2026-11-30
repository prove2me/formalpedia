-- Prove2me | solution 1 for Auto.aux_N3_middle_left_term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:14:14.444245+00:00
-- url     : https://prove2.me/submissions/5f0ce197-6c19-4dd4-bae7-166a16090cdd

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_52.hex_88.Thm_Auto_aux_C_derivativeEstimateForG_nonneg
public import Theorems.hex_91.hex_e3.Thm_Auto_aux_N3_middle_left_prod
public import Theorems.hex_c9.hex_ff.Thm_Auto_aux_C_derivativeEstimateForG_two_le_fiftyFour
public import Theorems.hex_e7.hex_5c.Thm_Auto_aux_N3_two_one_bound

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
    C_derivativeEstimateForG
        (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendLeft).length *
        (∏ j, C_gaussianBumpDecay
          ((((OrderedFinpartition.atomic 1).extendMiddle
            aux_faaAtomicOneIndex).extendLeft).partSize j) 5) ≤
      459542937600 := by
  calc
    C_derivativeEstimateForG
        (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendLeft).length *
        (∏ j, C_gaussianBumpDecay
          ((((OrderedFinpartition.atomic 1).extendMiddle
            aux_faaAtomicOneIndex).extendLeft).partSize j) 5) =
        C_derivativeEstimateForG
          (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendLeft).length *
          (C_gaussianBumpDecay 2 5 * C_gaussianBumpDecay 1 5) := by
      rw [aux_N3_middle_left_prod]
    _ ≤ C_derivativeEstimateForG
          (((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).extendLeft).length *
          (328320 * 25920) :=
      mul_le_mul_of_nonneg_left aux_N3_two_one_bound
        (aux_C_derivativeEstimateForG_nonneg _)
    _ = C_derivativeEstimateForG 2 * (328320 * 25920) := by
      simp [OrderedFinpartition.extendLeft_length, OrderedFinpartition.extendMiddle_length,
        OrderedFinpartition.atomic_length]
    _ ≤ 54 * (328320 * 25920) :=
      mul_le_mul_of_nonneg_right aux_C_derivativeEstimateForG_two_le_fiftyFour (by norm_num)
    _ = 459542937600 := by norm_num
end Auto

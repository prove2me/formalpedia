-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_three_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:22:09.471106+00:00
-- url     : https://prove2.me/submissions/b5a9b61a-0d6d-49b3-a148-dfc6df1690e4

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_16.hex_73.Thm_Auto_aux_sum_orderedFinpartition_three
public import Theorems.hex_b5.hex_57.Thm_Auto_aux_N3_111_term_le
public import Theorems.hex_ea.hex_c7.Thm_Auto_aux_N3_11_middle_term_le
public import Theorems.hex_53.hex_da.Thm_Auto_aux_N3_middle_left_term_le
public import Theorems.hex_0e.hex_dd.Thm_Auto_aux_N3_middle_middle_term_le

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
    (∑ c : OrderedFinpartition 3,
      C_derivativeEstimateForG c.length *
        (∏ j, C_gaussianBumpDecay (c.partSize j) 5)) ≤
      8464708402398720 := by
  let summand : OrderedFinpartition 3 → ℝ := fun c =>
    C_derivativeEstimateForG c.length *
      (∏ j, C_gaussianBumpDecay (c.partSize j) 5)
  change (∑ c : OrderedFinpartition 3, summand c) ≤ 8464708402398720
  rw [aux_sum_orderedFinpartition_three summand]
  exact calc
    summand ((OrderedFinpartition.atomic 1).extendLeft.extendLeft) +
        summand ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle (0 : Fin 2)) +
          summand ((OrderedFinpartition.atomic 1).extendLeft.extendMiddle (1 : Fin 2)) +
            summand (((OrderedFinpartition.atomic 1).extendMiddle
              aux_faaAtomicOneIndex).extendLeft) +
              summand (((OrderedFinpartition.atomic 1).extendMiddle
                aux_faaAtomicOneIndex).extendMiddle
                aux_faaAtomicOneMiddleIndex) ≤
      8463329722368000 + 459542937600 + 459542937600 + 459542937600 + 51217920 := by
        dsimp [summand]
        exact add_le_add
          (add_le_add
            (add_le_add
              (add_le_add aux_N3_111_term_le
                (aux_N3_11_middle_term_le (0 : Fin 2)))
              (aux_N3_11_middle_term_le (1 : Fin 2)))
            aux_N3_middle_left_term_le)
          aux_N3_middle_middle_term_le
    _ = 8464708402398720 := by norm_num
end Auto

-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_three_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:28:18.1153+00:00
-- url     : https://prove2.me/submissions/3de7c477-a881-4aa7-8106-6eeaa0771c53

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_b1.hex_4a.Thm_Auto_aux_C_faaDiBruno_three_sum_bound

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
    C_faaDiBruno 3 < 255689986286813184 := by
  rw [C_faaDiBruno, if_neg (by norm_num)]
  calc
    (2 : ℝ) ^ (3 + 1) *
        ∑ c : OrderedFinpartition 3,
          C_derivativeEstimateForG c.length *
            (∏ j, C_gaussianBumpDecay (c.partSize j) (3 + 2)) =
        16 *
          ∑ c : OrderedFinpartition 3,
            C_derivativeEstimateForG c.length *
              (∏ j, C_gaussianBumpDecay (c.partSize j) 5) := by norm_num
    _ ≤ 16 * 8464708402398720 :=
      mul_le_mul_of_nonneg_left aux_C_faaDiBruno_three_sum_bound (by norm_num)
    _ = 135435334438379520 := by norm_num
    _ < 255689986286813184 := by norm_num
end Auto

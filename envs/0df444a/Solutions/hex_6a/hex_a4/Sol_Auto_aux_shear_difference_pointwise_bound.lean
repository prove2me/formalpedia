-- Prove2me | solution 1 for Auto.aux_shear_difference_pointwise_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:49.935156+00:00
-- url     : https://prove2.me/submissions/dfa781a3-17ff-4800-b119-fda1de0714b6

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_58.hex_9a.Thm_Auto_aux_translation_difference_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {f : RealPlane → ℝ} (hf : MemW0 f) (t q : ℝ) :
    (∫ v : RealPlane, ‖standardBump q *
      (f (v - q • (t, t)) - f v)‖) ≤
      (2 * ∫ v : RealPlane, ‖f v‖) * |standardBump q| := by
  simp_rw [norm_mul]
  rw [integral_const_mul, Real.norm_eq_abs]
  calc
    |standardBump q| * (∫ v : RealPlane, ‖f (v - q • (t, t)) - f v‖) ≤
        |standardBump q| * (2 * ∫ v : RealPlane, ‖f v‖) :=
      mul_le_mul_of_nonneg_left (aux_translation_difference_bound hf _) (abs_nonneg _)
    _ = (2 * ∫ v : RealPlane, ‖f v‖) * |standardBump q| := by ring
end Auto

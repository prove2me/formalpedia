-- Prove2me | solution 1 for SYK.GaussianConcentration.product_standardGaussian_lower_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:02.657312+00:00
-- url     : https://prove2.me/submissions/52917ee6-a76b-4a40-ab3b-96dc58be6dd2

module
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Theorems.hex_4c.hex_91.Thm_SYK_GaussianConcentration_product_standardGaussian_upper_tail

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution
    {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L t : ℝ)
    (hL : 0 < L) (ht : 0 < t)
    (hLip : LipschitzWith L.toNNReal F) :
    standardGaussianMeasureOnEuclidean ι
        {x | (∫ y, F y ∂standardGaussianMeasureOnEuclidean ι) - F x > t} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * L ^ 2))) := by
  convert product_standardGaussian_upper_tail (fun x => -F x) L t hL ht hLip.neg using 2
  · simp only [sub_eq_neg_add]
    rw [MeasureTheory.integral_neg]
    ext
    simp [add_comm]
end SYK.GaussianConcentration

-- Prove2me | solution 1 for SYK.CLT.normalizedGaussianSquares_fourth_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:13:02.620772+00:00
-- url     : https://prove2.me/submissions/5582fc26-26c7-4898-a7ab-9d850b57ecb9

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
public import Definitions.hex_34.hex_03.Def_SYK_Probability_IndependentMoments
public import Definitions.hex_e8.hex_b9.Def_SYK_CLT_Quadratic_IndependentFourthMoment
public import Theorems.hex_48.hex_6c.Thm_SYK_CLT_centeredGaussianSquares_sum_fourth_moment
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT
variable {ι : Type*} [Fintype ι]
namespace SYK.CLT
theorem _root_.solution
    (hcard : 0 < Fintype.card ι) :
    (∫ g : ι → ℝ,
      ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
        ∑ i : ι, centeredGaussianSquare (g i)) ^ 4
      ∂gaussianCouplings ι) =
      3 + 12 / (Fintype.card ι : ℝ) := by
  have hM : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
  have hMne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hM
  have hsqrt : Real.sqrt (Fintype.card ι : ℝ) ^ 4 =
      (Fintype.card ι : ℝ) ^ 2 := by
    nlinarith [Real.sq_sqrt hM.le]
  calc
    (∫ g : ι → ℝ,
      ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
        ∑ i : ι, centeredGaussianSquare (g i)) ^ 4
      ∂gaussianCouplings ι) =
        ((Real.sqrt (Fintype.card ι : ℝ))⁻¹) ^ 4 *
          (3 * (Fintype.card ι : ℝ) ^ 2 +
            12 * (Fintype.card ι : ℝ)) := by
          simp only [mul_pow, integral_const_mul,
            centeredGaussianSquares_sum_fourth_moment]
    _ = 3 + 12 / (Fintype.card ι : ℝ) := by
      rw [inv_pow, hsqrt]
      field_simp
end SYK.CLT

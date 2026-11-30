-- Prove2me | solution 1 for SYK.GaussianConcentration.product_standardGaussian_hasSubgaussianMGF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:43.244321+00:00
-- url     : https://prove2.me/submissions/98d3a4f6-1287-43ac-81c1-eaea726dcfa3

module
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Theorems.hex_18.hex_b3.Thm_SYK_GaussianConcentration_gaussian_cov_bound
public import Theorems.hex_10.hex_08.Thm_SYK_GaussianConcentration_herbst_of_cov_bound
public import Theorems.hex_22.hex_b1.Thm_SYK_GaussianConcentration_integrable_exp_smul_lipschitz

section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace SYK.GaussianConcentration
private theorem product_standardGaussian_mgf_le
    {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (hL : 0 < L)
    (hLip : LipschitzWith L.toNNReal F) (t : ℝ) :
    mgf (fun x => F x - ∫ y, F y ∂standardGaussianMeasureOnEuclidean ι)
        (standardGaussianMeasureOnEuclidean ι) t ≤
      Real.exp (L ^ 2 * t ^ 2 / 2) :=
  herbst_of_cov_bound F L hLip (gaussian_cov_bound F L hL hLip) t
private lemma eq_const_of_lipschitz_zero {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ)
    (hLip : LipschitzWith (0 : ℝ≥0) F) (x : EuclideanSpace ℝ ι) :
    F x = F 0 := by
  apply dist_eq_zero.mp
  apply le_antisymm
  · simpa using hLip.dist_le_mul x 0
  · exact dist_nonneg
private theorem centered_eq_zero_of_lipschitz_zero {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ)
    (hLip : LipschitzWith (0 : ℝ≥0) F) (x : EuclideanSpace ℝ ι) :
    F x - ∫ y, F y ∂standardGaussianMeasureOnEuclidean ι = 0 := by
  have hconst : ∀ y, F y = F 0 := fun y => eq_const_of_lipschitz_zero F hLip y
  have hmean : ∫ y, F y ∂standardGaussianMeasureOnEuclidean ι = F 0 := by
    simp_rw [hconst]
    simp
  rw [hconst x, hmean, sub_self]
end SYK.GaussianConcentration
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution
    {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : LipschitzWith L.toNNReal F) :
    HasSubgaussianMGF
      (fun x => F x - ∫ y, F y ∂standardGaussianMeasureOnEuclidean ι)
      (Real.toNNReal (L ^ 2)) (standardGaussianMeasureOnEuclidean ι) := by
  rcases hL.eq_or_lt with hL0 | hLpos
  · subst L
    have hcenter :
        (fun x => F x - ∫ y, F y ∂standardGaussianMeasureOnEuclidean ι) =
          (fun _ => 0) := by
      funext x
      exact centered_eq_zero_of_lipschitz_zero F (by simpa using hLip) x
    simp [hcenter]
  · refine ⟨fun t => ?_, fun t => ?_⟩
    · apply integrable_exp_smul_lipschitz
        (fun x => F x - ∫ y, F y ∂standardGaussianMeasureOnEuclidean ι) L
      simpa only [add_zero] using hLip.sub
        (LipschitzWith.const (∫ y, F y ∂standardGaussianMeasureOnEuclidean ι))
    · have hmgf := product_standardGaussian_mgf_le F L hLpos hLip t
      have hcoe : ((Real.toNNReal (L ^ 2) : ℝ≥0) : ℝ) = L ^ 2 :=
        Real.coe_toNNReal _ (sq_nonneg L)
      rw [hcoe]
      exact hmgf
end SYK.GaussianConcentration

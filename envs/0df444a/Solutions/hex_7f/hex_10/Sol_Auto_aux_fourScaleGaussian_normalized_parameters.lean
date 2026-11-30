-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_normalized_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:42:20.535791+00:00
-- url     : https://prove2.me/submissions/41faa113-3eca-477c-b7a4-3c8e07b84cef

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution
    {muMinus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus) (hlambdaMinus : 0 < lambdaMinus)
    (hlambdaPlus : 0 < lambdaPlus)
    (hscale0 : 2 * muMinus ≤ 2 * lambdaMinus)
    (hscale1 : 2 * lambdaMinus ≤ lambdaPlus)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    0 ≤ muMinus * Real.sqrt |nu| / lambdaMinus ∧
      muMinus * Real.sqrt |nu| / lambdaMinus ≤ 1 ∧
      0 ≤ muMinus * Real.sqrt |nu| / lambdaPlus ∧
      muMinus * Real.sqrt |nu| / lambdaPlus ≤ 1 ∧
      0 < muMinus * Real.sqrt |nu| / lambdaPlus ∧
      muMinus * Real.sqrt |nu| / lambdaPlus ≤ lambdaMinus / lambdaPlus ∧
      lambdaMinus / lambdaPlus ≤ 1 / 2 := by
  have habsPos : 0 < |nu| := abs_pos.mpr (ne_of_lt hnu.2)
  have habsLe : |nu| ≤ 1 := by
    rw [abs_of_nonpos hnu.2.le]
    linarith [hnu.1]
  have hsqrtPos : 0 < Real.sqrt |nu| := Real.sqrt_pos.2 habsPos
  have hsqrtLe : Real.sqrt |nu| ≤ 1 := Real.sqrt_le_one.2 habsLe
  have hmuLambdaMinus : muMinus ≤ lambdaMinus := by linarith
  have hmuLambdaPlus : muMinus ≤ lambdaPlus := by linarith
  have hnumMinus : muMinus * Real.sqrt |nu| ≤ lambdaMinus := by
    calc
      muMinus * Real.sqrt |nu| ≤ muMinus * 1 :=
        mul_le_mul_of_nonneg_left hsqrtLe hmuMinus.le
      _ = muMinus := by ring
      _ ≤ lambdaMinus := hmuLambdaMinus
  have hnumPlus : muMinus * Real.sqrt |nu| ≤ lambdaPlus := by
    calc
      muMinus * Real.sqrt |nu| ≤ muMinus * 1 :=
        mul_le_mul_of_nonneg_left hsqrtLe hmuMinus.le
      _ = muMinus := by ring
      _ ≤ lambdaPlus := hmuLambdaPlus
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg hmuMinus.le hsqrtPos.le) hlambdaMinus.le
  · exact (div_le_one₀ hlambdaMinus).2 hnumMinus
  · exact div_nonneg (mul_nonneg hmuMinus.le hsqrtPos.le) hlambdaPlus.le
  · exact (div_le_one₀ hlambdaPlus).2 hnumPlus
  · exact div_pos (mul_pos hmuMinus hsqrtPos) hlambdaPlus
  · apply (div_le_div_iff₀ hlambdaPlus hlambdaPlus).2
    exact mul_le_mul_of_nonneg_right hnumMinus hlambdaPlus.le
  · apply (div_le_iff₀ hlambdaPlus).2
    nlinarith
end Auto

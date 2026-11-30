-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_t_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:55:51.400891+00:00
-- url     : https://prove2.me/submissions/c578a76b-318d-4cc6-a7d3-54a0d1d529ea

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
    {muMinus muPlus lambdaMinus lambdaPlus : ℝ}
    (hmuMinus : 0 < muMinus) (hmuPlus : 0 < muPlus)
    (hlambdaMinus : 0 < lambdaMinus) (hlambdaPlus : 0 < lambdaPlus)
    (hscale0 : 2 * muMinus ≤ 2 * lambdaMinus)
    (hscale1 : 2 * lambdaMinus ≤ lambdaPlus)
    (hscale2 : lambdaPlus ≤ muPlus) :
    Real.sqrt 3 / 2 ≤
      Real.sqrt (muPlus ^ 2 - muMinus ^ 2) / lambdaPlus := by
  have _hmuPlus := hmuPlus
  have _hlambdaMinus := hlambdaMinus
  have hmuMinusHalf : muMinus ≤ lambdaPlus / 2 := by
    linarith
  have hmuPlusSq : lambdaPlus ^ 2 ≤ muPlus ^ 2 := by
    simpa only [pow_two] using
      mul_self_le_mul_self hlambdaPlus.le hscale2
  have hmuMinusSq : muMinus ^ 2 ≤ (lambdaPlus / 2) ^ 2 := by
    exact (sq_le_sq₀ hmuMinus.le (by positivity)).2 hmuMinusHalf
  have hdiff : (3 / 4 : ℝ) * lambdaPlus ^ 2 ≤ muPlus ^ 2 - muMinus ^ 2 := by
    nlinarith
  have hdiffNonneg : 0 ≤ muPlus ^ 2 - muMinus ^ 2 := by
    nlinarith [sq_nonneg lambdaPlus]
  rw [le_div_iff₀ hlambdaPlus]
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hdiffNonneg]
  have hsqrtThree : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith
end Auto

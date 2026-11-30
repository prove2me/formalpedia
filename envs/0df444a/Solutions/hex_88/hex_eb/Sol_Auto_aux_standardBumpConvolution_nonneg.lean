-- Prove2me | solution 1 for Auto.aux_standardBumpConvolution_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:30:40.861476+00:00
-- url     : https://prove2.me/submissions/b8fc78e8-34ac-44ea-a23e-13f872938321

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
theorem _root_.solution (f g : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ℝ) :
    0 ≤ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x := by
  rw [MeasureTheory.convolution_mul]
  exact integral_nonneg fun t => mul_nonneg (hf t) (hg (x - t))
end Auto

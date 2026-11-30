-- Prove2me | solution 1 for Auto.aux_secondGaussianQ_eq_gaussianBumpQuotients
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:57:19.086543+00:00
-- url     : https://prove2.me/submissions/bfe95d48-13c7-4d41-ac49-e299495cb683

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
theorem _root_.solution (phiHat : ℝ → ℂ) (mu lambda : ℝ)
    (hlambda : lambda ≠ 0) :
    aux_secondGaussianQ phiHat mu lambda =
      (fun xi : ℝ => gaussianBumpQuotient (mu / lambda) phiHat (lambda * xi)) -
        gaussianBumpQuotient mu phiHat := by
  funext xi
  simp only [aux_secondGaussianQ, gaussianBumpQuotient, Pi.sub_apply]
  have hscale : (mu / lambda) * (lambda * xi) = mu * xi := by
    field_simp
  rw [hscale]
  ring
end Auto

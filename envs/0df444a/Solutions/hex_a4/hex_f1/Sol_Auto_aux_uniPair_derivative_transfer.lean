-- Prove2me | solution 1 for Auto.aux_uniPair_derivative_transfer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:56:40.857495+00:00
-- url     : https://prove2.me/submissions/ba4f4ff3-3d3d-4497-9762-2835d2c8f235

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_2d.hex_6e.Thm_Auto_aux_uniPairK_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution
    (f : ℝ → ℝ) (hfcompact : HasCompactSupport f) (hfsmooth : ContDiff ℝ 1 f) (x : ℝ) :
    HasDerivAt (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK)
      ((deriv f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] aux_uniPairK) x) x := by
  exact hfcompact.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    hfsmooth aux_uniPairK_integrable.locallyIntegrable x
end Auto

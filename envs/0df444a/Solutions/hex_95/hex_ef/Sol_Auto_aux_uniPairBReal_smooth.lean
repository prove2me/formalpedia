-- Prove2me | solution 1 for Auto.aux_uniPairBReal_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:55:08.427128+00:00
-- url     : https://prove2.me/submissions/a49663f6-d0cf-4456-b98c-9e3633a33efe

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_d3.hex_9d.Thm_Auto_aux_uniPairPhase_smooth

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : ContDiff ℝ (⊤ : ℕ∞) aux_uniPairBReal := by
  exact contDiff_const.sub (Real.contDiff_sin.comp aux_uniPairPhase_smooth)
end Auto

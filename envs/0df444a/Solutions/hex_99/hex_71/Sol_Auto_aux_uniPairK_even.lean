-- Prove2me | solution 1 for Auto.aux_uniPairK_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:22:42.469271+00:00
-- url     : https://prove2.me/submissions/06e1467c-a042-4d60-8d3c-03ad1d754d86

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) : aux_uniPairK (-x) = aux_uniPairK x := by
  simpa [aux_uniPairK] using (aux_uniPairKappa.normed_neg (μ := volume) x)
end Auto

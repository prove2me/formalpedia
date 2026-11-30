-- Prove2me | solution 1 for Auto.aux_C_faaDiBruno_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:09:26.521055+00:00
-- url     : https://prove2.me/submissions/901c0bbd-9753-4083-bede-609565ee5396

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_3f.hex_6c.Thm_Auto_aux_C_derivativeEstimateForG_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution : C_faaDiBruno 0 ≤ 72 := by
  rw [C_faaDiBruno, if_pos rfl]
  have hderiv : C_derivativeEstimateForG 0 ≤ 3 := by
    simpa using aux_C_derivativeEstimateForG_le 0
  have hdecay : C_gaussianBumpDecay 0 2 = 12 := by
    norm_num [C_gaussianBumpDecay]
  rw [hdecay]
  calc
    2 * C_derivativeEstimateForG 0 * 12 ≤ 2 * 3 * 12 := by gcongr
    _ = 72 := by norm_num
end Auto

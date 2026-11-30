-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_frequencyAnnulus_subset_annulusOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:03:09.789143+00:00
-- url     : https://prove2.me/submissions/1f14f8b1-a93f-43f4-8df2-e28ef1b6d448

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution :
    aux_frequencyAnnulus ⊆ aux_sd_annulusOne 1 ((2 : ℝ) ^ 2) := by
  intro xi hxi
  change 1 / ((2 : ℝ) ^ 2) ≤ |xi| ∧ |xi| ≤ (2 : ℝ) ^ 2 * 1
  rcases hxi with hxi | hxi
  · constructor
    · rw [abs_of_nonpos (by linarith [hxi.2])]
      norm_num
      linarith [hxi.2]
    · rw [abs_of_nonpos (by linarith [hxi.2])]
      norm_num
      linarith [hxi.1]
  · constructor
    · rw [abs_of_nonneg (by linarith [hxi.1])]
      norm_num
      linarith [hxi.1]
    · rw [abs_of_nonneg (by linarith [hxi.1])]
      norm_num
      linarith [hxi.2]
end Auto

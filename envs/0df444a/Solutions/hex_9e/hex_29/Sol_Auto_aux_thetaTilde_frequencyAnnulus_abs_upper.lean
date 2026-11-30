-- Prove2me | solution 1 for Auto.aux_thetaTilde_frequencyAnnulus_abs_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:27.876849+00:00
-- url     : https://prove2.me/submissions/a000cf79-f67f-48f4-9226-ad96f1fe04dd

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
theorem _root_.solution {xi : ℝ}
    (hxi : xi ∈ aux_frequencyAnnulus) : |xi| ≤ 1 := by
  rcases hxi with hxi | hxi
  · rw [abs_of_nonpos (by linarith [hxi.2])]
    linarith [hxi.1]
  · rw [abs_of_nonneg (by linarith [hxi.1])]
    exact hxi.2
end Auto

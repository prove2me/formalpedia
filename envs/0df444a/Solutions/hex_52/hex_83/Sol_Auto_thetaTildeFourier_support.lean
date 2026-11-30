-- Prove2me | solution 1 for Auto.thetaTildeFourier_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:49.645443+00:00
-- url     : https://prove2.me/submissions/de3be5ab-4cf9-4cb6-9170-f6cba077286e

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_7e.hex_bd.Thm_Auto_aux_thetaPrimitive_tilde_fourier_support

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Function.support (FourierTransform.fourier
      (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ))) ⊆
      aux_frequencyAnnulus :=
  aux_thetaPrimitive_tilde_fourier_support b
end Auto

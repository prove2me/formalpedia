-- Prove2me | solution 1 for Auto.tThetaTildeFourier_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:26.156923+00:00
-- url     : https://prove2.me/submissions/19f8182e-dac7-4045-ac07-a64c7229fa0a

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_37.hex_2d.Thm_Auto_aux_thetaPrimitive_T_tilde_fourier_support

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
      (fun x : ℝ => (aux_sd_T (windowBasedBumpFunctions.thetaTilde b) x : ℂ))) ⊆
      aux_frequencyAnnulus :=
  aux_thetaPrimitive_T_tilde_fourier_support b
end Auto

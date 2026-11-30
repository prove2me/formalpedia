-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_tilde_fourier_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:48.52514+00:00
-- url     : https://prove2.me/submissions/20485eeb-4003-455c-af3f-dee455c36057

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_81.hex_b6.Thm_Auto_aux_thetaPrimitive_tilde_fourier_zero_of_not_annulus
public import Theorems.hex_cc.hex_c8.Thm_Auto_aux_thetaPrimitive_tilde_fourier_zero_at_zero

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
      aux_frequencyAnnulus := by
  intro xi hmem
  by_contra hxi
  apply Function.mem_support.mp hmem
  by_cases hxi0 : xi = 0
  · subst xi
    exact aux_thetaPrimitive_tilde_fourier_zero_at_zero b
  · exact aux_thetaPrimitive_tilde_fourier_zero_of_not_annulus b xi hxi hxi0
end Auto

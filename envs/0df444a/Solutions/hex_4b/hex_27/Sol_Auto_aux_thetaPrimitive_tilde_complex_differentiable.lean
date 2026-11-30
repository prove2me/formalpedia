-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_tilde_complex_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:01:59.238425+00:00
-- url     : https://prove2.me/submissions/47b1ec9f-061d-4ace-82c9-2bce421c73aa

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
theorem _root_.solution
    (b : windowBasedBumpFunctions) :
    Differentiable ℝ (fun x : ℝ => (windowBasedBumpFunctions.thetaTilde b x : ℂ)) := by
  intro x
  exact (aux_thetaPrimitive_tilde_hasDerivAt b x).ofReal_comp.differentiableAt
end Auto

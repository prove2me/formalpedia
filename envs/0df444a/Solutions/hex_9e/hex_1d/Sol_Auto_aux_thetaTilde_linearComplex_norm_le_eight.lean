-- Prove2me | solution 1 for Auto.aux_thetaTilde_linearComplex_norm_le_eight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:43.001137+00:00
-- url     : https://prove2.me/submissions/dde25942-8e59-4fe6-944d-5d10893c6a12

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_71.hex_8a.Thm_Auto_aux_thetaTilde_linearComplex_norm

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution :
    ‖(2 * Real.pi * Complex.I : ℂ)‖ ≤ 8 := by
  rw [aux_thetaTilde_linearComplex_norm]
  nlinarith [Real.pi_le_four]
end Auto

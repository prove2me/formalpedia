-- Prove2me | solution 1 for Auto.aux_thetaTilde_linearComplex_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:05:38.701122+00:00
-- url     : https://prove2.me/submissions/fd848d59-9428-49f4-8b86-a6c124e11271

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
    ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
  norm_num [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg Real.pi_pos.le, Complex.norm_I]
end Auto

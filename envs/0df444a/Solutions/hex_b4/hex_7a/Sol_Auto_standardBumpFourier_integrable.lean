-- Prove2me | solution 1 for Auto.standardBumpFourier_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:57:56.687821+00:00
-- url     : https://prove2.me/submissions/d15e21ec-aade-44f9-9032-e86ea0834e76

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_4f.hex_9f.Thm_Auto_aux_fourier_standardBump_support
public import Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    Integrable (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact aux_standardBumpComplex_fourier_contDiff.continuous
  · apply isCompact_Icc.of_isClosed_subset isClosed_closure
    exact closure_minimal aux_fourier_standardBump_support isClosed_Icc
end Auto

-- Prove2me | solution 1 for Auto.aux_standardBumpFourier_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:00:33.041716+00:00
-- url     : https://prove2.me/submissions/13c3bcb8-bf26-4a48-beaa-dee118f3fd7f

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4f.hex_9f.Thm_Auto_aux_fourier_standardBump_support
public import Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution :
    Integrable (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact aux_standardBumpComplex_fourier_contDiff.continuous
  · apply isCompact_Icc.of_isClosed_subset isClosed_closure
    exact closure_minimal aux_fourier_standardBump_support isClosed_Icc
end Auto

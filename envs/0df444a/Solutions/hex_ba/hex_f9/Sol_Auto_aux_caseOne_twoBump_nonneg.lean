-- Prove2me | solution 1 for Auto.aux_caseOne_twoBump_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:21:04.46239+00:00
-- url     : https://prove2.me/submissions/19dc2ca5-b850-40c0-9593-66c3fa8c9a86

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    0 ≤ C_twoBumpEstimate (3 / 2) (3 / 2) := by
  norm_num [C_twoBumpEstimate]
  exact Real.rpow_nonneg (by norm_num) _
end Auto

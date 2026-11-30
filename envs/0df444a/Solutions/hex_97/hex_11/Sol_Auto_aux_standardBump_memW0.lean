-- Prove2me | solution 1 for Auto.aux_standardBump_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:08:42.475789+00:00
-- url     : https://prove2.me/submissions/1fbf4ae1-f978-4788-b142-982c963448f9

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution : MemW0 standardBump := by
  convert aux_standardBumpRescale_memW0 (t := 1) (by norm_num) using 1
  ext x
  simp [standardBumpRescale]
end Auto

-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.scratch_bumpTriangle_const_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:22:36.517098+00:00
-- url     : https://prove2.me/submissions/18781bd5-bec7-4289-a018-86ad528460c6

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
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution :
    aux_C_bumpTriangleNat 1 1 2 2 = C_bumpTriangle 1 1 2 2 := by
  norm_num [aux_C_bumpTriangleNat, C_bumpTriangle, C_bumpTriangleTilde,
    Real.rpow_natCast]
end Auto.aux_caseTwo.ScratchCase2Fourier

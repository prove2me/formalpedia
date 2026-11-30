-- Prove2me | solution 1 for Auto.aux_uniPairProfile_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:45:29.282908+00:00
-- url     : https://prove2.me/submissions/9edd47ad-0bd9-4334-b65e-44a6b0ac6eb9

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_ff.hex_21.Thm_Auto_aux_uniPairK_nonneg
public import Theorems.hex_2d.hex_6e.Thm_Auto_aux_uniPairK_integrable
public import Theorems.hex_fb.hex_08.Thm_Auto_aux_uniPairK_mass
public import Theorems.hex_1e.hex_6d.Thm_Auto_aux_standardBumpConvolution_le_one
public import Theorems.hex_f8.hex_38.Thm_Auto_aux_standardBumpFiniteDensity_integrable
public import Theorems.hex_a4.hex_c6.Thm_Auto_aux_standardBumpFiniteDensity_le_one
public import Theorems.hex_c1.hex_0d.Thm_Auto_aux_standardBumpFiniteDensity_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution (x : ℝ) : aux_uniPairProfile x ≤ 1 := by
  apply aux_standardBumpConvolution_le_one aux_uniPairDensity aux_uniPairK
  · exact aux_standardBumpFiniteDensity_integrable 4
  · exact aux_uniPairK_integrable
  · exact fun y => aux_standardBumpFiniteDensity_nonneg 4 y
  · exact fun y => aux_standardBumpFiniteDensity_le_one 4 y
  · exact aux_uniPairK_nonneg
  · exact aux_uniPairK_mass
end Auto

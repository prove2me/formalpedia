-- Prove2me | solution 1 for Auto.aux_uniPairProfile_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:32:12.557929+00:00
-- url     : https://prove2.me/submissions/974f975e-9a32-4ce5-b377-55fde005dae3

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_b7.hex_72.Thm_Auto_aux_uniPairK_compact
public import Theorems.hex_41.hex_af.Thm_Auto_aux_uniPairK_smooth
public import Theorems.hex_f8.hex_38.Thm_Auto_aux_standardBumpFiniteDensity_integrable


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution :
    ContDiff ℝ (⊤ : ℕ∞) aux_uniPairProfile := by
  exact aux_uniPairK_compact.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (aux_standardBumpFiniteDensity_integrable 4).locallyIntegrable aux_uniPairK_smooth
end Auto

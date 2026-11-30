-- Prove2me | solution 1 for Auto.aux_sMultiplierScale_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:43:26.995781+00:00
-- url     : https://prove2.me/submissions/b360a11f-f30a-4996-aafb-d05a687e3725

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A
public import Theorems.hex_c5.hex_81.Thm_Auto_sqrt_sq_add_sq_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) : SpacedSequence (aux_sMultiplierScale γ i) := by
  classical
  by_cases h : γ.orientation i = 0
  · simpa [aux_sMultiplierScale, h] using
      sqrt_sq_add_sq_mem_A (γ.scales_spaced i 0) (γ.scales_spaced i 1)
  · simpa [aux_sMultiplierScale, h] using
      smul_mem_A (γ.scales_spaced i 1) (Real.sqrt_pos.2 (by norm_num))
end Auto

-- Prove2me | solution 1 for Auto.aux_hKernelMaxScale_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:10:16.617624+00:00
-- url     : https://prove2.me/submissions/93bb1887-529d-4792-9d2d-d49463bf2c36

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_30.hex_eb.Thm_Auto_aux_hKernelShiftedScale_spaced
public import Theorems.hex_64.hex_58.Thm_Auto_max_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (m : Fin 2) : SpacedSequence (aux_hKernelMaxScale γ i m) := by
  exact max_mem_A (aux_hKernelShiftedScale_spaced γ i m 0)
    (aux_hKernelShiftedScale_spaced γ i m 1)
end Auto

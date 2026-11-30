-- Prove2me | solution 1 for Auto.aux_sequenceDistance_scale_hKernelShiftedScale_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:31.256877+00:00
-- url     : https://prove2.me/submissions/80ffbe77-1521-464d-933a-1a14b5e76949

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within
public import Theorems.hex_93.hex_be.Thm_Auto_aux_spacedSequence_monotone


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (m r : Fin 2) :
    SequenceDistance (γ.scales i r) (aux_hKernelShiftedScale γ i m r) ≤ 1 := by
  fin_cases m
  · apply aux_sequenceDistance_le_of_within
    intro j
    constructor
    · norm_num [aux_hKernelShiftedScale]
    · norm_num [aux_hKernelShiftedScale]
      exact aux_spacedSequence_monotone (γ.scales_spaced i r) (by omega)
  · apply aux_sequenceDistance_le_of_within
    intro j
    constructor
    · norm_num [aux_hKernelShiftedScale]
      exact aux_spacedSequence_monotone (γ.scales_spaced i r) (by omega)
    · norm_num [aux_hKernelShiftedScale]
      exact aux_spacedSequence_monotone (γ.scales_spaced i r) (by omega)
end Auto

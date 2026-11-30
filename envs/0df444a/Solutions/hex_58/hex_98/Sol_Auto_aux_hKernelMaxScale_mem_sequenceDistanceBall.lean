-- Prove2me | solution 1 for Auto.aux_hKernelMaxScale_mem_sequenceDistanceBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:45.804896+00:00
-- url     : https://prove2.me/submissions/e4db040e-5231-42ac-a01f-30892c8c92bf

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le
public import Theorems.hex_4c.hex_b8.Thm_Auto_aux_hKernelShiftedScale_mem_sequenceDistanceBall
public import Theorems.hex_74.hex_14.Thm_Auto_aux_hKernelMaxScale_spaced
public import Theorems.hex_48.hex_f0.Thm_Auto_aux_sequenceDistance_le_of_within


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (m : Fin 2) :
    aux_hKernelMaxScale γ i m ∈
      sequenceDistanceBall (γ.scales i 1) (geometricDelta γ) := by
  constructor
  · exact aux_hKernelMaxScale_spaced γ i m
  apply aux_sequenceDistance_le_of_within
  have hzero := aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i m 0
  have hone := aux_hKernelShiftedScale_mem_sequenceDistanceBall γ i m 1
  have hzero_within : WithinSequenceDistance (γ.scales i 1)
      (aux_hKernelShiftedScale γ i m 0) (geometricDelta γ) :=
    aux_withinSequenceDistance_of_sequenceDistance_le (γ.scales_spaced i 1) hzero.2
  have hone_within : WithinSequenceDistance (γ.scales i 1)
      (aux_hKernelShiftedScale γ i m 1) (geometricDelta γ) :=
    aux_withinSequenceDistance_of_sequenceDistance_le (γ.scales_spaced i 1) hone.2
  intro j
  constructor
  · unfold aux_hKernelMaxScale
    exact le_max_of_le_left (hzero_within j).1
  · unfold aux_hKernelMaxScale
    exact max_le (hzero_within j).2 (hone_within j).2
end Auto

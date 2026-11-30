-- Prove2me | solution 1 for Auto.aux_hKernelShiftedScale_mem_sequenceDistanceBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:45.746276+00:00
-- url     : https://prove2.me/submissions/288d97bb-675f-4dbe-95d1-baa9e8f43709

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_a5.hex_23.Thm_Auto_aux_sequencePairDistance_succ_le_geometricDelta
public import Theorems.hex_30.hex_eb.Thm_Auto_aux_hKernelShiftedScale_spaced
public import Theorems.hex_76.hex_92.Thm_Auto_aux_sequenceDistance_scale_hKernelShiftedScale_le_one
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm
public import Theorems.hex_3f.hex_dd.Thm_Auto_sequenceDistance_triangle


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
    aux_hKernelShiftedScale γ i m r ∈
      sequenceDistanceBall (γ.scales i 1) (geometricDelta γ) := by
  constructor
  · exact aux_hKernelShiftedScale_spaced γ i m r
  fin_cases r
  · calc
      SequenceDistance (γ.scales i 1) (aux_hKernelShiftedScale γ i m 0) ≤
          SequenceDistance (γ.scales i 1) (γ.scales i 0) +
            SequenceDistance (γ.scales i 0) (aux_hKernelShiftedScale γ i m 0) :=
        sequenceDistance_triangle _ _ _
      _ ≤ SequenceDistance (γ.scales i 1) (γ.scales i 0) + 1 := by
        exact add_le_add_right
          (aux_sequenceDistance_scale_hKernelShiftedScale_le_one γ i m 0) _
      _ ≤ (geometricDelta γ : WithTop ℕ) := by
        rw [sequenceDistance_comm]
        simpa [sequencePairDistance] using
          aux_sequencePairDistance_succ_le_geometricDelta γ i
  · have hshift := aux_sequenceDistance_scale_hKernelShiftedScale_le_one γ i m 1
    have hdelta := aux_sequencePairDistance_succ_le_geometricDelta γ i
    calc
      SequenceDistance (γ.scales i 1) (aux_hKernelShiftedScale γ i m 1) ≤ 1 := hshift
      _ ≤ sequencePairDistance (γ.scales i) + 1 := by
        simp
      _ ≤ (geometricDelta γ : WithTop ℕ) := hdelta
end Auto

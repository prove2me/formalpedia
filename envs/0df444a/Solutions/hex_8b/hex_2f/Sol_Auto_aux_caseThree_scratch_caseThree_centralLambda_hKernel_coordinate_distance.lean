-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_centralLambda_hKernel_coordinate_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:19.803151+00:00
-- url     : https://prove2.me/submissions/3f607ab4-6408-42ef-bc69-72dbd2c36b18

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_cb.hex_8f.Thm_Auto_aux_caseThree_scratch_caseThree_centralLambda_hKernelShiftedScale_distance
public import Theorems.hex_40.hex_41.Thm_Auto_aux_caseThree_scratch_caseThree_centralLambda_hKernelMaxScale_distance

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (l : ℤ)
    (hl : l.natAbs ≤ geometricDelta γ) (e : Fin 2)
    (q : SequencePair × Fin 2) (hq : q ∈ aux_hKernelGaussianMultiset γ i) (s : Fin 2) :
    SequenceDistance (fun j => γ.scales i 1 (j + l + (e : ℤ) - 1)) (q.1 s) ≤
      ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by
  classical
  by_cases horientation : γ.orientation i = 0
  · simp only [aux_hKernelGaussianMultiset, if_pos horientation,
      Multiset.mem_add, Multiset.mem_singleton] at hq
    rcases hq with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
    · fin_cases s <;>
        simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelMaxScale_distance γ i l hl e 0
    · fin_cases s
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelMaxScale_distance γ i l hl e 0
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelMaxScale_distance γ i l hl e 1
    · fin_cases s
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelMaxScale_distance γ i l hl e 1
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelMaxScale_distance γ i l hl e 0
    · fin_cases s <;>
        simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelMaxScale_distance γ i l hl e 1
    · fin_cases s
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 0 0
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 0 1
    · fin_cases s
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 1 0
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 1 1
  · simp only [aux_hKernelGaussianMultiset, if_neg horientation,
      Multiset.mem_add, Multiset.mem_singleton] at hq
    rcases hq with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
    · fin_cases s <;>
        simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 0 1
    · fin_cases s
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 0 1
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 1 1
    · fin_cases s
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 1 1
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 0 1
    · fin_cases s <;>
        simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 1 1
    · fin_cases s
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 0 0
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 0 1
    · fin_cases s
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 1 0
      · simpa [aux_sequencePairOf] using
          scratch_caseThree_centralLambda_hKernelShiftedScale_distance γ i l hl e 1 1
end Auto.aux_caseThree

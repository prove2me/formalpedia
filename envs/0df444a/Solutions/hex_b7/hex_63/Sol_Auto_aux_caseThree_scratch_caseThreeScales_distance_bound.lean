-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThreeScales_distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:12.598074+00:00
-- url     : https://prove2.me/submissions/af04d76c-46a3-4395-93bd-19a48df36d43

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_41.hex_de.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaMinus_spaced
public import Theorems.hex_b9.hex_4d.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaPlus_spaced
public import Theorems.hex_69.hex_1f.Thm_Auto_aux_caseThree_scratch_caseThreeSlotNat_spaced
public import Theorems.hex_f5.hex_96.Thm_Auto_aux_caseThree_scratch_caseThreeSlotNat_distance_bound
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm
public import Theorems.hex_f9.hex_0e.Thm_Auto_sequenceDistance_pow_two_smul_le
public import Theorems.hex_3f.hex_dd.Thm_Auto_sequenceDistance_triangle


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
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k)
    (hcentral : ι.1.2.natAbs ≤ geometricDelta γ) (b : ℕ) (m : Fin 2 → ℕ) :
    sequencePairDistance
      (scratch_caseThreeScales γ i (scratch_caseThreeLambdaMinus γ ι i)
        (scratch_caseThreeLambdaPlus γ ι i) b m) ≤
      (C_gaussianDominationCombinedDistance : WithTop ℕ) *
        ((geometricDelta γ + aux_natPairWeight m : ℕ) : WithTop ℕ) := by
  let lamMinus : ℤ → ℝ := scratch_caseThreeLambdaMinus γ ι i
  let lamPlus : ℤ → ℝ := scratch_caseThreeLambdaPlus γ ι i
  let p : SequencePair := (scratch_caseThreeSlotNat γ i lamMinus lamPlus b).1
  let d : ℕ := geometricDelta γ
  have hminus : SpacedSequence lamMinus := by
    simpa [lamMinus] using scratch_caseThreeLambdaMinus_spaced γ ι i
  have hplus : SpacedSequence lamPlus := by
    simpa [lamPlus] using scratch_caseThreeLambdaPlus_spaced γ ι i
  have hp₀ : SpacedSequence (p 0) := by
    simpa [p] using scratch_caseThreeSlotNat_spaced γ i lamMinus lamPlus hminus hplus b 0
  have hp₁ : SpacedSequence (p 1) := by
    simpa [p] using scratch_caseThreeSlotNat_spaced γ i lamMinus lamPlus hminus hplus b 1
  have hbase : SequenceDistance (p 0) (p 1) ≤ ((2 * d : ℕ) : WithTop ℕ) := by
    simpa [sequencePairDistance, p, d] using
      scratch_caseThreeSlotNat_distance_bound γ ι i hcentral b
  have hleft : SequenceDistance (fun j => (2 : ℝ) ^ (m 0) * p 0 j) (p 0) ≤
      ((m 0 : ℕ) : WithTop ℕ) := by
    rw [sequenceDistance_comm]
    have hdist := sequenceDistance_pow_two_smul_le hp₀ ((m 0 : ℕ) : ℤ)
    simpa [zpow_natCast, Int.natAbs_natCast] using hdist
  have hright : SequenceDistance (p 1) (fun j => (2 : ℝ) ^ (m 1) * p 1 j) ≤
      ((m 1 : ℕ) : WithTop ℕ) := by
    have hdist := sequenceDistance_pow_two_smul_le hp₁ ((m 1 : ℕ) : ℤ)
    simpa [zpow_natCast, Int.natAbs_natCast] using hdist
  change SequenceDistance (fun j => (2 : ℝ) ^ (m 0) * p 0 j)
      (fun j => (2 : ℝ) ^ (m 1) * p 1 j) ≤ _
  calc
    SequenceDistance (fun j => (2 : ℝ) ^ (m 0) * p 0 j)
        (fun j => (2 : ℝ) ^ (m 1) * p 1 j) ≤
        SequenceDistance (fun j => (2 : ℝ) ^ (m 0) * p 0 j) (p 0) +
          SequenceDistance (p 0) (fun j => (2 : ℝ) ^ (m 1) * p 1 j) :=
      sequenceDistance_triangle _ _ _
    _ ≤ (m 0 : WithTop ℕ) +
          (SequenceDistance (p 0) (p 1) +
            SequenceDistance (p 1) (fun j => (2 : ℝ) ^ (m 1) * p 1 j)) := by
      gcongr
      exact sequenceDistance_triangle _ _ _
    _ ≤ (m 0 : WithTop ℕ) + ((2 * d : ℕ) : WithTop ℕ) + m 1 := by
      simpa [add_assoc] using add_le_add hbase hright
    _ ≤ (C_gaussianDominationCombinedDistance : WithTop ℕ) *
        ((d + aux_natPairWeight m : ℕ) : WithTop ℕ) := by
      norm_num [C_gaussianDominationCombinedDistance]
      norm_cast
      simp only [aux_natPairWeight]
      omega
end Auto.aux_caseThree

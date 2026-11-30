-- Prove2me | solution 1 for Auto.aux_reductionGaussianExpansion_pair_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:51:20.050911+00:00
-- url     : https://prove2.me/submissions/f1ce2e21-8fc6-4e85-a91b-276f20942d9d

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm
public import Theorems.hex_f9.hex_0e.Thm_Auto_sequenceDistance_pow_two_smul_le
public import Theorems.hex_3f.hex_dd.Thm_Auto_sequenceDistance_triangle


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (D : ReductionData) (h : ℕ)
    (w : aux_ReductionBracketDominationWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.B)
    (m : Fin 2 → ℕ) :
    sequencePairDistance (gaussianExpansionPair (w.scales b) m) ≤
      ((2 * (1 + h) + m 0 + m 1 : ℕ) : WithTop ℕ) := by
  let p : SequencePair := w.scales b
  have hp0 : SpacedSequence (p 0) := by
    simpa [p] using w.scales_in_A b hb 0
  have hp1 : SpacedSequence (p 1) := by
    simpa [p] using w.scales_in_A b hb 1
  have hbase : SequenceDistance (p 0) (p 1) ≤
      ((2 * (1 + h) : ℕ) : WithTop ℕ) := by
    simpa [sequencePairDistance, p] using w.pair_distance b hb
  have hleft : SequenceDistance (fun j => (2 : ℝ) ^ (m 0) * p 0 j) (p 0) ≤
      ((m 0 : ℕ) : WithTop ℕ) := by
    rw [sequenceDistance_comm]
    have hdist := sequenceDistance_pow_two_smul_le hp0 ((m 0 : ℕ) : ℤ)
    simpa [zpow_natCast, Int.natAbs_natCast] using hdist
  have hright : SequenceDistance (p 1) (fun j => (2 : ℝ) ^ (m 1) * p 1 j) ≤
      ((m 1 : ℕ) : WithTop ℕ) := by
    have hdist := sequenceDistance_pow_two_smul_le hp1 ((m 1 : ℕ) : ℤ)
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
    _ ≤ (m 0 : WithTop ℕ) + ((2 * (1 + h) : ℕ) : WithTop ℕ) + m 1 := by
      simpa [add_assoc] using add_le_add hbase hright
    _ ≤ ((2 * (1 + h) + m 0 + m 1 : ℕ) : WithTop ℕ) := by
      norm_cast
      omega
end Auto

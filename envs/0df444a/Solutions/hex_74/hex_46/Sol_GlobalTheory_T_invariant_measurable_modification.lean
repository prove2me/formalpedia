-- Prove2me | solution 1 for GlobalTheory.T.invariant_measurable_modification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:39:32.816577+00:00
-- url     : https://prove2.me/submissions/f48043cc-e911-4580-83fe-7a42e54d68d2

import Mathlib
import Definitions.hex_d3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantMeasurableModification
import Mathlib
import Definitions.hex_e4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantMeasurableModificationStatement
import Theorems.hex_d8.hex_e6.Thm_GlobalTheory_exists_measurable_invariant_modification_of_closedSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] (M : Subgroup K) (μK : Measure K),
    IsClosed (M : Set K) → μK.IsHaarMeasure → ∀ φ : K → ℝ≥0∞, AEMeasurable φ μK → (∀ m ∈ M, ∀ k : K, φ (m * k) = φ k) →
    ∃ ψ : K → ℝ≥0∞, ∃ N : Set K, Measurable ψ ∧ MeasurableSet N ∧ μK N = 0 ∧ (∀ m ∈ M, ∀ k : K, m * k ∈ N ↔ k ∈ N) ∧
      (∀ m ∈ M, ∀ k : K, ψ (m * k) = ψ k) ∧ ∀ k, k ∉ N → φ k = ψ k := by
  first | exact @GlobalTheory.exists_measurable_invariant_modification_of_closedSubgroup | exact GlobalTheory.exists_measurable_invariant_modification_of_closedSubgroup | (intros; apply GlobalTheory.exists_measurable_invariant_modification_of_closedSubgroup <;> assumption)
end _root_.GlobalTheory.T

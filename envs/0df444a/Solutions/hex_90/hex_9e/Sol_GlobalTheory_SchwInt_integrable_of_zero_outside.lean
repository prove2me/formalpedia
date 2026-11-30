-- Prove2me | solution 1 for GlobalTheory.SchwInt.integrable_of_zero_outside
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:07:28.526381+00:00
-- url     : https://prove2.me/submissions/25a54e5b-99c2-4a9e-9f49-9ad0ea53f551

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwInt
namespace GlobalTheory.SchwInt
theorem _root_.solution {P E : Type} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] [SecondCountableTopology P] [NormedAddCommGroup E]
    (μ : Measure P) [IsFiniteMeasureOnCompacts μ] {f : P → E} (hf : Continuous f)
    {C : Set P} (hC : IsCompact C) (h0 : ∀ p ∉ C, f p = 0) : Integrable f μ := by
  obtain ⟨M, hM⟩ := (hC.image hf).isBounded.exists_norm_le
  have hM' : ∀ p, ‖f p‖ ≤ max M 0 := by
    intro p
    by_cases hp : p ∈ C
    · exact (hM _ ⟨p, hp, rfl⟩).trans (le_max_left _ _)
    · simp [h0 p hp]
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := C) ?_ h0
  exact Measure.integrableOn_of_bounded (M := max M 0) hC.measure_lt_top.ne
    hf.aestronglyMeasurable (Filter.Eventually.of_forall hM')
end GlobalTheory.SchwInt

-- Prove2me | solution 1 for GlobalTheory.T.embedding_integral_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:23:58.498005+00:00
-- url     : https://prove2.me/submissions/30b70a8f-ef3e-4df6-9c89-52624d7adb40

import Mathlib
import Definitions.hex_52.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuous
import Mathlib
import Definitions.hex_17.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuousStatement
import Theorems.hex_dd.hex_f1.Thm_GlobalTheory_padicAlgCl_embedding_bounded_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [TopologicalSpace O] [IsTopologicalRing O], IsAdic (IsLocalRing.maximalIdeal O) → ∀ (ι : O →+* PadicAlgCl l), (∀ z : ℤ_[l], ι (algebraMap ℤ_[l] O z) = algebraMap ℚ_[l] (PadicAlgCl l) (z : ℚ_[l])) → (∀ a, ‖ι a‖ ≤ 1) ∧ (∀ a ∈ IsLocalRing.maximalIdeal O, ‖ι a‖ < 1) ∧ Continuous ι := by
  first | exact @GlobalTheory.padicAlgCl_embedding_bounded_continuous | exact GlobalTheory.padicAlgCl_embedding_bounded_continuous | (intros; apply GlobalTheory.padicAlgCl_embedding_bounded_continuous <;> assumption)
end _root_.GlobalTheory.T

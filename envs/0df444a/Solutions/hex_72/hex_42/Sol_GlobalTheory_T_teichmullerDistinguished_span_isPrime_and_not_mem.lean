-- Prove2me | solution 1 for GlobalTheory.T.teichmullerDistinguished_span_isPrime_and_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:50:54.575477+00:00
-- url     : https://prove2.me/submissions/09a5af19-fe33-4dff-a364-0ab534d7586a

import Mathlib
import Definitions.hex_56.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedSpanIsPrimeAndNotMem
import Definitions.hex_b0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedSpanIsPrimeAndNotMemStatement
import Theorems.hex_94.hex_6f.Thm_GlobalTheory_teichmuller_distinguished_span_isPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [ValuationRing O] [CharP O l] [PerfectRing O l] (x : O), x ≠ 0 → ¬ IsUnit x → IsAdicComplete (Ideal.span {x}) O → ∀ (e : ℕ) (w E' : WittVector l O), 0 < e → IsUnit w → E' = WittVector.teichmuller l x ^ e + ((l : ℕ) : WittVector l O) * w → (Ideal.span {E'}).IsPrime ∧ ((l : ℕ) : WittVector l O) ∉ Ideal.span {E'} := by
  first | exact @GlobalTheory.teichmuller_distinguished_span_isPrime | exact GlobalTheory.teichmuller_distinguished_span_isPrime | (intros; apply GlobalTheory.teichmuller_distinguished_span_isPrime <;> assumption)
end _root_.GlobalTheory.T

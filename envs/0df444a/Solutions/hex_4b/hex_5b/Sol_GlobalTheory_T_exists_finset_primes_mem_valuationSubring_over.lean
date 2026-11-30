-- Prove2me | solution 1 for GlobalTheory.T.exists_finset_primes_mem_valuationSubring_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:12:48.921519+00:00
-- url     : https://prove2.me/submissions/a5075230-01f3-4944-ae93-7da488913bde

import Mathlib
import Definitions.hex_37.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetPrimesMemValuationSubringOver
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_b1.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetPrimesMemValuationSubringOverStatement
import Theorems.hex_de.hex_4c.Thm_GlobalTheory_exists_finset_primes_forall_mem_valuationSubring


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (s : Finset F), ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ V : ValuationSubring F, ((q : ℕ) : F) ∈ V.nonunits → ∀ x ∈ s, x ∈ V := by
  first | exact @GlobalTheory.exists_finset_primes_forall_mem_valuationSubring | exact GlobalTheory.exists_finset_primes_forall_mem_valuationSubring | (intros; apply GlobalTheory.exists_finset_primes_forall_mem_valuationSubring <;> assumption)
end _root_.GlobalTheory.T

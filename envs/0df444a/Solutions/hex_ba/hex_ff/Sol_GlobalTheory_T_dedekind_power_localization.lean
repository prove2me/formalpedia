-- Prove2me | solution 1 for GlobalTheory.T.dedekind_power_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:59:16.169732+00:00
-- url     : https://prove2.me/submissions/cb0326c3-a727-40a3-88a2-1b7c0192f6ee

import Mathlib
import Definitions.hex_6e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLocalContinuousCongruenceSection
import Mathlib
import Definitions.hex_0f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DedekindPowerLocalization
import Theorems.hex_27.hex_aa.Thm_GlobalTheory_dedekind_pow_maximal_mul_mem_span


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
theorem _root_.solution : ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (f : B), f ≠ 0 → ∀ (P : Ideal B), P.IsMaximal → ∃ N : ℕ, ∀ b ∈ P ^ N, ∃ s : B, s ∉ P ∧ s * b ∈ Ideal.span {f} := by
  first | (exact @GlobalTheory.dedekind_pow_maximal_mul_mem_span) | (exact GlobalTheory.dedekind_pow_maximal_mul_mem_span) | (intros; apply GlobalTheory.dedekind_pow_maximal_mul_mem_span <;> assumption)
end _root_.GlobalTheory.T

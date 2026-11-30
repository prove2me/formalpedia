-- Prove2me | solution 1 for GlobalTheory.T.finite_type_function_character_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:30:38.29189+00:00
-- url     : https://prove2.me/submissions/f31e1363-c9e9-4302-b65f-742943500c49

import Mathlib
import Definitions.hex_dd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeFunctionCharacterExpansion
import Mathlib
import Definitions.hex_d4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeFunctionCharacterExpansionStatement
import Theorems.hex_74.hex_b9.Thm_GlobalTheory_exists_sum_distinct_chars_of_mem_span_char_mul_pow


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
theorem _root_.solution : ∀ (G : Type) [Monoid G] (L : G → ℂ) (f : G → ℂ), f ∈ Submodule.span ℂ (Set.range fun p : (G →* ℂˣ) × ℕ => fun s : G => ((p.1 s : ℂˣ) : ℂ) * L s ^ p.2) → ∃ (N K : ℕ) (χ : Fin N → G →* ℂˣ) (c : Fin N → Fin (K + 1) → ℂ), Function.Injective χ ∧ ∀ t, f t = ∑ i, ∑ k, c i k * ((χ i t : ℂˣ) : ℂ) * L t ^ (k : ℕ) := by
  first | exact @GlobalTheory.exists_sum_distinct_chars_of_mem_span_char_mul_pow | exact GlobalTheory.exists_sum_distinct_chars_of_mem_span_char_mul_pow | (intros; apply GlobalTheory.exists_sum_distinct_chars_of_mem_span_char_mul_pow <;> assumption)
end _root_.GlobalTheory.T

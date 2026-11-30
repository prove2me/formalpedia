-- Prove2me | solution 1 for GlobalTheory.T.exponential_polynomial_char_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:24:52.611976+00:00
-- url     : https://prove2.me/submissions/37ef0102-725e-4973-8d6f-6966973beb4d

import Mathlib
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan
import Mathlib
import Definitions.hex_a4.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpanStatement
import Theorems.hex_7a.hex_36.Thm_GlobalTheory_character_mem_span_translates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [CommGroup G] (L : G → ℝ), (∀ x y, L (x * y) = L x + L y) → (∃ t, L t ≠ 0) → ∀ (ι : Type) [Fintype ι] (χ : ι → G →* ℂˣ), Function.Injective χ → ∀ (P : ι → ℂ[X]) (i₀ : ι), P i₀ ≠ 0 → (fun t => ((χ i₀ t : ℂˣ) : ℂ)) ∈ Submodule.span ℂ (Set.range fun s : G => fun t : G => ∑ i, (P i).eval ((L (s * t) : ℝ) : ℂ) * ((χ i (s * t) : ℂˣ) : ℂ)) := by
  first | exact @GlobalTheory.character_mem_span_translates | exact GlobalTheory.character_mem_span_translates | (intros; apply GlobalTheory.character_mem_span_translates <;> assumption)
end _root_.GlobalTheory.T

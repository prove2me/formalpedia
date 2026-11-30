-- Prove2me | solution 1 for GlobalTheory.character_mem_span_translates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:57:57.882807+00:00
-- url     : https://prove2.me/submissions/918d0bd9-da87-4343-88e3-c0920af92e92

import Mathlib
import Definitions.hex_0a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialCharSpan
import Theorems.hex_7e.hex_85.Thm_GlobalTheory_TranslateSpan_mem_spanTr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (G : Type) [CommGroup G] (L : G → ℝ), (∀ x y, L (x * y) = L x + L y) → (∃ t, L t ≠ 0) →
    ∀ (ι : Type) [Fintype ι] (χ : ι → G →* ℂˣ), Function.Injective χ →
    ∀ (P : ι → ℂ[X]) (i₀ : ι), P i₀ ≠ 0 →
      (fun t => ((χ i₀ t : ℂˣ) : ℂ)) ∈ Submodule.span ℂ (Set.range fun s : G => fun t : G =>
        ∑ i, (P i).eval ((L (s * t) : ℝ) : ℂ) * ((χ i (s * t) : ℂˣ) : ℂ)) :=
  fun _ _ L hL h0 _ _ χ hχ P i₀ hP =>
    TranslateSpan.mem_spanTr L χ hL h0 hχ i₀ _ P rfl hP
end GlobalTheory

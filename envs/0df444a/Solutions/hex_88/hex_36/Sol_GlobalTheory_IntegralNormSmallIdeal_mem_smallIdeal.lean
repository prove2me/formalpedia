-- Prove2me | solution 1 for GlobalTheory.IntegralNormSmallIdeal.mem_smallIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:54:04.815688+00:00
-- url     : https://prove2.me/submissions/41c275b1-462a-4f00-8edf-7ddc15ef294a

import Mathlib
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlaceOfEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralNormSmallIdeal
open NumberField
namespace GlobalTheory.IntegralNormSmallIdeal
theorem _root_.solution {l : ℕ} [Fact (Nat.Prime l)] {E : Type} [Field E]
    (c : E →+* PadicAlgCl l) (x : 𝓞 E) : x ∈ smallIdeal c ↔ ‖c (x : E)‖ < 1 := Iff.rfl
end GlobalTheory.IntegralNormSmallIdeal

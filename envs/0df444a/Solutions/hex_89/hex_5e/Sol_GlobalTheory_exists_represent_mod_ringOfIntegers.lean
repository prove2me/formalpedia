-- Prove2me | solution 1 for GlobalTheory.exists_represent_mod_ringOfIntegers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:23:48.400078+00:00
-- url     : https://prove2.me/submissions/1fcd26ef-192d-430b-aec2-65cf4ba246aa

import Mathlib
import Definitions.hex_bd.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepresentModRingOfIntegers
import Theorems.hex_13.hex_36.Thm_GlobalTheory_exists_represent_mod_of_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {E : Type} [Field E] [NumberField E] (N : ℕ)
    (hN : 0 < N) (T : 𝓞 E →+ ℤ)
    (hT : ∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T (c * d)) → ∃ b : 𝓞 E, c = N • b)
    (f : 𝓞 E →+ ℤ) : ∃ x : 𝓞 E, ∀ c : 𝓞 E, (N : ℤ) ∣ f c - T (c * x) :=
  exists_represent_mod_of_basis (RingOfIntegers.basis E) N hN T hT f
end GlobalTheory

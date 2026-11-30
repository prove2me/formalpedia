-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_le_iff_mem_mul_of_span_0f325339b9e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:30.997331+00:00
-- url     : https://prove2.me/submissions/38ebbba2-eb0b-4130-9c2e-8cdf65004d69

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
theorem _root_.solution {I 𝔠 𝔟 : Ideal (𝓞 F)} (hb : 𝔟 ≠ ⊥) {x : 𝓞 F} (h : I * 𝔟 = Ideal.span {x}) :
    I ≤ 𝔠 ↔ x ∈ 𝔠 * 𝔟 := by
  rw [← Ideal.span_singleton_le_iff_mem, ← h, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le, mul_dvd_mul_iff_right hb]
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani

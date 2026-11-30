-- Prove2me | solution 1 for GlobalTheory.T.localization_away_injective_atPrime_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:37:52.824366+00:00
-- url     : https://prove2.me/submissions/9644d26e-74f4-4faf-b565-1c6feb8c4fbd

import Mathlib
import Definitions.hex_06.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAwayInjectiveAtPrimeOfDvd
import Mathlib
import Definitions.hex_c4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAwayInjectiveAtPrimeOfDvdStatement
import Theorems.hex_e1.hex_bd.Thm_GlobalTheory_localization_away_injective_of_dvd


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (𝔭 : Ideal R) [𝔭.IsPrime], ∃ t ∉ 𝔭, ∀ (c : R), t ∣ c → ∀ κ : Localization.Away c →+* Localization.AtPrime 𝔭, κ.comp (algebraMap R (Localization.Away c)) = algebraMap R (Localization.AtPrime 𝔭) → Function.Injective κ := by
  first | exact @GlobalTheory.localization_away_injective_of_dvd | exact GlobalTheory.localization_away_injective_of_dvd | (intros; apply GlobalTheory.localization_away_injective_of_dvd <;> assumption)
end _root_.GlobalTheory.T

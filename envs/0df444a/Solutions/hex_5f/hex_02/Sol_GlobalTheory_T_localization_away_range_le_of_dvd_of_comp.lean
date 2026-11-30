-- Prove2me | solution 1 for GlobalTheory.T.localization_away_range_le_of_dvd_of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:37:56.939213+00:00
-- url     : https://prove2.me/submissions/133af07b-8ba8-4689-8d89-bba5484cb8f2

import Mathlib
import Definitions.hex_a7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAwayRangeLeOfDvdOfComp
import Mathlib
import Definitions.hex_3f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationAwayRangeLeOfDvdOfCompStatement
import Theorems.hex_f7.hex_28.Thm_P2M_GlobalTheory_away_range_le_of_dvd__6a5973afb460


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (P : Type) [CommRing P] (g : R →+* P) (c c' : R), c ∣ c' → ∀ (κ : Localization.Away c →+* P) (κ' : Localization.Away c' →+* P), κ.comp (algebraMap R (Localization.Away c)) = g → κ'.comp (algebraMap R (Localization.Away c')) = g → κ.range ≤ κ'.range := by
  first | exact @GlobalTheory.away_range_le_of_dvd' | exact GlobalTheory.away_range_le_of_dvd' | (intros; apply GlobalTheory.away_range_le_of_dvd' <;> assumption)
end _root_.GlobalTheory.T

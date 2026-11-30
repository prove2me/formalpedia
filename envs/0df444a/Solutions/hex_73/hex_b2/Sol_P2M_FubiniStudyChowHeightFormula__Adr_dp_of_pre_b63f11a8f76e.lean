-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_dp_of_pre_b63f11a8f76e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:47:28.472733+00:00
-- url     : https://prove2.me/submissions/dc7d2d4a-747b-4c98-886b-acc98f383c50

import Mathlib
import Definitions.hex_b3.hex_e6.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpSplit
import Definitions.hex_04.hex_07.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpOfPre
import Theorems.hex_2c.hex_2b.Thm_P2M_FubiniStudyChowHeightFormula__Adr_dp_of_pre__31b6f6759614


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
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution : ∀ (B : Type) [CommRing B] (J : Ideal B) (γ : ℕ → B → B) (s : Set B), IsPreDP J γ → J = Ideal.span s → (∀ x ∈ s, ∀ m n : ℕ, n ≠ 0 → γ m (γ n x) = (m.uniformBell n : B) * γ (m * n) x) → ∃ δ : DividedPowers J, δ.dpow = γ := dp_of_pre'
end FubiniStudyChowHeightFormula₂.Adr

-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_dp_split_a3c0e305d11f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:55:24.446422+00:00
-- url     : https://prove2.me/submissions/450b30c0-a774-443a-aa29-03c3171b10b7

import Mathlib
import Definitions.hex_b3.hex_e6.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpSplit
import Definitions.hex_04.hex_07.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_DpOfPre
import Theorems.hex_d7.hex_d4.Thm_P2M_FubiniStudyChowHeightFormula__Adr_dp_split__c723de189b5f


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
theorem _root_.solution : ∀ (B : Type) [CommRing B] (J : Ideal B) (δ : DividedPowers J) (P : Type) [CommRing P] [Algebra B P] (ε : P →ₐ[B] B) (𝔞 : Ideal P) (η : DividedPowers 𝔞), (∀ p, p ∈ 𝔞 ↔ ε p = 0) → ∃ θ : DividedPowers (J.map (algebraMap B P) ⊔ 𝔞), IsDPMorphism δ θ (algebraMap B P) ∧ ∀ n, ∀ p ∈ 𝔞, θ.dpow n p = η.dpow n p := dp_split'
end FubiniStudyChowHeightFormula₂.Adr

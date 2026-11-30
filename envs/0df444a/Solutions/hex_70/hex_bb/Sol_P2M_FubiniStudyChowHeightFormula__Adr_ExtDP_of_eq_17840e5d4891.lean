-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_ExtDP_of_eq_17840e5d4891
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:20:05.230748+00:00
-- url     : https://prove2.me/submissions/385e1788-f637-4fc7-887c-e4663ba71f86

import Mathlib
import Definitions.hex_2f.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsDividedPowersAug
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id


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
variable {R B : Type} [CommRing R] [CommRing B] {I : Ideal R} {J : Ideal B}
namespace FubiniStudyChowHeightFormula₂.Adr
namespace ExtDP
theorem _root_.solution {κ : DividedPowers I} {f : R →+* B} {δ : DividedPowers J} {J' : Ideal B}
    (δ' : DividedPowers J') (h : J' = J ⊔ I.map f) (h₁ : IsDPMorphism δ δ' (RingHom.id B))
    (h₂ : IsDPMorphism κ δ' f) : ExtDP κ f δ := by
  subst h
  exact ⟨δ', h₁, h₂⟩
end ExtDP
end FubiniStudyChowHeightFormula₂.Adr

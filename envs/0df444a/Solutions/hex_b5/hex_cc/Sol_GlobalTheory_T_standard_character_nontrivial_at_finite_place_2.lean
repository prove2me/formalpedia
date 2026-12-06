-- Prove2me | solution 2 for GlobalTheory.T.standard_character_nontrivial_at_finite_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:08:18.365489+00:00
-- url     : https://prove2.me/submissions/d0f23974-b21a-40b8-9bc9-665cbaa51fbc

import Mathlib
import Definitions.hex_a8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterNontrivialAtFinitePlace
import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_26.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterNontrivialAtFinitePlaceStatement
import Theorems.hex_93.hex_14.Thm_GlobalTheory_PsiLocNontriv_exists_psiLoc_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FinHeis
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ v : HeightOneSpectrum (𝓞 F), ∃ t : Fv F v, psiLoc ψ v t ≠ 1 := by
  first | exact @GlobalTheory.PsiLocNontriv.exists_psiLoc_ne_one | exact GlobalTheory.PsiLocNontriv.exists_psiLoc_ne_one | (intros; apply GlobalTheory.PsiLocNontriv.exists_psiLoc_ne_one <;> assumption)
end _root_.GlobalTheory.T

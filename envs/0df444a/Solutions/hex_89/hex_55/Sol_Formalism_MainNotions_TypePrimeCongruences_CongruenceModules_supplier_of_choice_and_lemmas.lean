-- Prove2me | solution 1 for Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.supplier_of_choice_and_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:23:50.603657+00:00
-- url     : https://prove2.me/submissions/fae5c352-b9f6-458c-9129-4b8f74801d28

import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InSpanAdd
import Definitions.hex_05.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceAnnihilatesCharacterPart
import Theorems.hex_80.hex_d3.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_congruence_annihilation_lemma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TypePrimeCongruences Formalism.MainNotions.TypePrimeCongruences.CongruenceModules
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Formalism.MainNotions
variable (D : D7)
namespace Formalism.MainNotions.TypePrimeCongruences.CongruenceModules
theorem _root_.solution (hO : TypePrimeCongruences.TypePrimeWildIdempotentChoice D) (h : SupplierRemainingLemmas D) : TypePrimeCongruences.TypePrimeChoiceConclusions D := by
  intro i k hl hG r ρ hr
  obtain ⟨h51, hrest⟩ := h i k hl hG r ρ hr
  refine ⟨h51, fun π hπ hd => ?_⟩
  obtain ⟨h52, h53⟩ := hrest π hπ hd
  exact ⟨hO i k hl hG r ρ hr π hπ hd, fun S hS _ => ⟨h52 hπ S hS, h53 hπ S hS, congruence_annihilation_lemma D i r ρ π S hS⟩⟩
end Formalism.MainNotions.TypePrimeCongruences.CongruenceModules

-- Prove2me | solution 1 for GlobalTheory.supplier_type_prime_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:26:40.443664+00:00
-- url     : https://prove2.me/submissions/f7859ab7-cd5e-4ea2-bdef-98877b842816

import Mathlib
import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_05.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceAnnihilatesCharacterPart
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LemmaOpenOfIntegrality
import Theorems.hex_c2.hex_ff.Thm_GlobalTheory_lemma_open_of_integrality
import Theorems.hex_89.hex_55.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_supplier_of_choice_and_lemmas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ D : D7, TypePrimeCongruences.TypePrimeConclusionsOfHypotheses D :=
  fun D hA => TypePrimeCongruences.CongruenceModules.supplier_of_choice_and_lemmas D hA.2.2.2 (lemma_open_of_integrality D hA.2.1)
end GlobalTheory

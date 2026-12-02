-- Prove2me | solution 1 for Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.congruence_annihilation_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:15:18.042715+00:00
-- url     : https://prove2.me/submissions/77eb2f6e-4e01-414e-85e9-f0867213b24b

import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InSpanAdd
import Definitions.hex_05.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceAnnihilatesCharacterPart
import Theorems.hex_e1.hex_84.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_congruence_annihilates_rho_part
import Theorems.hex_09.hex_63.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_congruence_annihilates_character_part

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
theorem _root_.solution (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (S : IdempotentChoiceData D.nd i)
    (hG : GoodCongruenceObjects D.nd r ρ π S) : PairedCharacterCondition.CoboundaryLemmaNoColumn (D := D) i r ρ π S :=
  ⟨fun φ w h1 h2 => congruence_annihilates_rho_part D.nd r ρ π S hG φ w h1 h2,
    fun c hc φ w h1 h2 => congruence_annihilates_character_part D.nd r ρ π S hG c hc φ w h1 h2⟩
end Formalism.MainNotions.TypePrimeCongruences.CongruenceModules

-- Prove2me | solution 1 for GlobalTheory.exportAll_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:33:15.134372+00:00
-- url     : https://prove2.me/submissions/2311bc5f-0f4d-4ba7-ba42-49af52b5f3e5

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistModuleAllCharacterPowersOfAdmissible
import Theorems.hex_d0.hex_73.Thm_GlobalTheory_ExportFromInputs_twistModule_all_character_powers_of_admissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory.TwAll
namespace GlobalTheory
theorem _root_.solution :
    ∀ (D : Formalism.BasicNotions.D7) (bkP : Formalism.MainNotions.BlochKatoReduction.BK D) (E : Formalism.MainNotions.IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ),
      Formalism.MainNotions.IntegralHeckeForms.admitted D bkP E N0 → admissibleIndexBoundAllPowers D.nexp (Formalism.MainNotions.BlochKatoReduction.pin bkP) N0 →
      ∀ i, D.ntw.NonzeroIndexPlace i → goodTwistExistsAllCoprimePowers D.nexp (Formalism.MainNotions.BlochKatoReduction.pin bkP) E N0 i := by
  rintro D bkP E N0 ⟨-, -, h3, -, h5, h7, -, -, h10, h11⟩ h2 i hi
  exact GlobalTheory.ExportFromInputs.twistModule_all_character_powers_of_admissible D.nexp _ E N0 h2 h3 h5 h7 h10 h11 i hi
end GlobalTheory

-- Prove2me | solution 1 for GlobalTheory.T.divisor_eq_of_sections_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:41:39.409794+00:00
-- url     : https://prove2.me/submissions/ba89d217-db30-413b-9b97-802c55bbb575

import Mathlib
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorEqOfSectionsEq
import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_34.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorEqOfSectionsEqStatement
import Theorems.hex_54.hex_12.Thm_GlobalTheory_Cartier_CartierDiv_eq_of_sections_eq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsAffine X] (D E : CartierDiv X),
    D.sections = E.sections → D = E := by
  first | exact @GlobalTheory.Cartier.CartierDiv.eq_of_sections_eq | exact GlobalTheory.Cartier.CartierDiv.eq_of_sections_eq | (intros; apply GlobalTheory.Cartier.CartierDiv.eq_of_sections_eq <;> assumption)
end _root_.GlobalTheory.T

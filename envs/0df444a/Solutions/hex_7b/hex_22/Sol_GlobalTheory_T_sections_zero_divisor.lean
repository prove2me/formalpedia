-- Prove2me | solution 1 for GlobalTheory.T.sections_zero_divisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:25.874904+00:00
-- url     : https://prove2.me/submissions/4bc1ce29-1410-482d-8a11-97635296e20c

import Mathlib
import Definitions.hex_2d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsZeroDivisor
import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_63.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsZeroDivisorStatement
import Theorems.hex_00.hex_d5.Thm_GlobalTheory_Cartier_CartierDiv_sections_zero_eq_one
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
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X], (0 : CartierDiv X).sections = 1 := by
  first | exact @GlobalTheory.Cartier.CartierDiv.sections_zero_eq_one | exact GlobalTheory.Cartier.CartierDiv.sections_zero_eq_one | (intros; apply GlobalTheory.Cartier.CartierDiv.sections_zero_eq_one <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.T.sections_principal_divisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:24.730907+00:00
-- url     : https://prove2.me/submissions/fb793c72-ff9b-4f35-a8bf-df51975e0724

import Mathlib
import Definitions.hex_2a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsPrincipalDivisor
import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_fc.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsPrincipalDivisorStatement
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
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] (g : X.functionFieldˣ),
    (principal g).sections = Submodule.span Γ(X, ⊤) {(g : X.functionField)⁻¹} := by
  first | exact @GlobalTheory.sections_principal | exact GlobalTheory.sections_principal | (intros; apply GlobalTheory.sections_principal <;> assumption)
end _root_.GlobalTheory.T

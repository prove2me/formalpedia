-- Prove2me | solution 1 for GlobalTheory.Cartier.SecAdd.sections_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:51.212825+00:00
-- url     : https://prove2.me/submissions/4695a0f2-95f4-4cae-aa81-52de461cc43b

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffineStatement
import Definitions.hex_ef.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsAddDivisor
import Theorems.hex_5f.hex_f6.Thm_GlobalTheory_Cartier_SecAdd_sections_add_of_loc
import Theorems.hex_69.hex_97.Thm_GlobalTheory_T_sections_locally_generated_affine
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.SecAdd
namespace GlobalTheory.Cartier.SecAdd
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsAffine X] (D E : CartierDiv X),
    (D + E).sections = D.sections * E.sections := by
  intro X _ _ D E
  exact sections_add_of_loc (fun D x g hg f hf => GlobalTheory.T.sections_locally_generated_affine X D x g hg f hf) D E
end GlobalTheory.Cartier.SecAdd

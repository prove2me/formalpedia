-- Prove2me | solution 1 for GlobalTheory.Cartier.CartierDiv.eq_of_sections_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:43:55.767952+00:00
-- url     : https://prove2.me/submissions/3031a666-cef0-4d16-927e-4f72152da36c

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffineStatement
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorEqOfSectionsEq
import Theorems.hex_9d.hex_49.Thm_GlobalTheory_Cartier_CartierDiv_regAt_div_of_sections_le
import Theorems.hex_be.hex_00.Thm_GlobalTheory_Cartier_CartierDiv_ext_of_isEqn
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_e5.hex_ca.Thm_GlobalTheory_Cartier_unitAt_iff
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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
namespace GlobalTheory.Cartier.CartierDiv
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsAffine X] (D E : CartierDiv X),
    D.sections = E.sections → D = E := by
  intro X _ _ D E h
  refine ext_of_isEqn fun x => ?_
  obtain ⟨g, hg⟩ := D.exists_isEqn x
  obtain ⟨g', hg'⟩ := E.exists_isEqn x
  have r1 := regAt_div_of_sections_le h.le hg hg'
  have r2 := regAt_div_of_sections_le h.ge hg' hg
  have hne : (g' : X.functionField) / g ≠ 0 := div_ne_zero g'.ne_zero g.ne_zero
  have hu : UnitAt x ((g' : X.functionField) / g) := (unitAt_iff hne).2 ⟨r1, by rw [inv_div]; exact r2⟩
  exact ⟨g', hg.iff_unitAt.2 hu, hg'⟩
end GlobalTheory.Cartier.CartierDiv

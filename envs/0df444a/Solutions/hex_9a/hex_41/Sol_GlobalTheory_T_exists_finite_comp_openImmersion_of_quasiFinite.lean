-- Prove2me | solution 1 for GlobalTheory.T.exists_finite_comp_openImmersion_of_quasiFinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:31.329023+00:00
-- url     : https://prove2.me/submissions/89f04003-fa9b-4b11-8089-7fcf0b8d7768

import Mathlib
import Definitions.hex_74.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCompOpenImmersionOfQuasiFinite
import Definitions.hex_4e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCompOpenImmersionOfQuasiFiniteStatement
import Theorems.hex_64.hex_e9.Thm_GlobalTheory_ZMTFin_exists_finite_openImmersion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (U X : Scheme.{0}) (f : U ⟶ X), IsNoetherian X → IsSeparated f → LocallyOfFiniteType f → QuasiCompact f → LocallyQuasiFinite f → ∃ (T : Scheme.{0}) (q : T ⟶ X) (j : U ⟶ T), IsFinite q ∧ IsOpenImmersion j ∧ j ≫ q = f := by
  first | exact @GlobalTheory.ZMTFin.exists_finite_openImmersion | exact GlobalTheory.ZMTFin.exists_finite_openImmersion | (intros; apply GlobalTheory.ZMTFin.exists_finite_openImmersion <;> assumption)
end _root_.GlobalTheory.T

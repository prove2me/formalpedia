-- Prove2me | solution 1 for GlobalTheory.T.generic_point_preimage_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:46:54.177202+00:00
-- url     : https://prove2.me/submissions/506ddeb5-be5e-4626-8c92-cad3340c9058

import Mathlib
import Definitions.hex_8e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPreimageGeneric
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
import Definitions.hex_2f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPreimageGenericStatement
import Theorems.hex_24.hex_b1.Thm_GlobalTheory_GenFiniteFibre_eq_genericPoint_of_apply_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T T' : Scheme.{0}) [IsIntegral T] [IsIntegral T'] (ρ : T' ⟶ T) (d : ℕ), IsGenFinite ρ d → ∀ x : T', ρ x = genericPoint T → x = genericPoint T' := by
  first | exact @GlobalTheory.GenFiniteFibre.eq_genericPoint_of_apply_eq | exact GlobalTheory.GenFiniteFibre.eq_genericPoint_of_apply_eq | (intros; apply GlobalTheory.GenFiniteFibre.eq_genericPoint_of_apply_eq <;> assumption)
end _root_.GlobalTheory.T

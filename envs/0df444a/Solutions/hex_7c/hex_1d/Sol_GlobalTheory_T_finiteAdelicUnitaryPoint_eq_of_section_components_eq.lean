-- Prove2me | solution 1 for GlobalTheory.T.finiteAdelicUnitaryPoint_eq_of_section_components_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:52:46.797591+00:00
-- url     : https://prove2.me/submissions/aaf5607f-4a2d-4295-9b63-889a2d991dea

import Mathlib
import Definitions.hex_0d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointEqOfSectionComponentsEq
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_0f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointEqOfSectionComponentsEqStatement
import Theorems.hex_17.hex_64.Thm_GlobalTheory_BCT_finU_eq_of_loc
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, ∀ S : Set (Pl E), IsSection S → ∀ x y : finU E n, (∀ w ∈ S, toSub (UL n w) (cLoc w (x : UA E n)) = toSub (UL n w) (cLoc w (y : UA E n))) → x = y := by
  first | exact @GlobalTheory.BCT.finU_eq_of_loc | exact GlobalTheory.BCT.finU_eq_of_loc | (intros; apply GlobalTheory.BCT.finU_eq_of_loc <;> assumption)
end _root_.GlobalTheory.T

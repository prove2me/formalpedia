-- Prove2me | solution 1 for GlobalTheory.T.padicInt_module_finite_of_separated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:37:16.770629+00:00
-- url     : https://prove2.me/submissions/755544ee-f581-4513-aaa8-b49c9175fce1

import Mathlib
import Definitions.hex_a8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntModuleFiniteOfSeparatedOfFiniteQuotientA
import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_77.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntModuleFiniteOfSeparatedOfFiniteQuotientAStatement
import Theorems.hex_47.hex_cd.Thm_GlobalTheory_padicInt_module_finite_of_separated_of_finite_quotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (X : Type) [AddCommGroup X] [Module ℤ_[l] X], Finite (X ⧸ LinearMap.range (LinearMap.lsmul ℤ_[l] X ((l : ℤ_[l]) ^ 1))) → (∀ x : X, (∀ r : ℕ, ∃ y, (l : ℤ_[l]) ^ r • y = x) → x = 0) → Module.Finite ℤ_[l] X := by
  first | exact @GlobalTheory.padicInt_module_finite_of_separated_of_finite_quotient | exact GlobalTheory.padicInt_module_finite_of_separated_of_finite_quotient | (intros; apply GlobalTheory.padicInt_module_finite_of_separated_of_finite_quotient <;> assumption)
end _root_.GlobalTheory.T

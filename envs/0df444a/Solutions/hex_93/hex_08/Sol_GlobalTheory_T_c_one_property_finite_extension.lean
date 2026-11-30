-- Prove2me | solution 1 for GlobalTheory.T.c_one_property_finite_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:22:29.349822+00:00
-- url     : https://prove2.me/submissions/03b976af-c40b-4c9e-8ff9-629bbd4be9fa

import Mathlib
import Definitions.hex_b3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_COnePropertyFiniteExtension
import Mathlib
import Definitions.hex_35.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_COnePropertyFiniteExtensionStatement
import Theorems.hex_72.hex_81.Thm_GlobalTheory_c_one_of_finite_extension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L], (∀ (n d : ℕ) (f : MvPolynomial (Fin n) K), f.IsHomogeneous d → 0 < d → d < n → ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0) → (∀ (n d : ℕ) (f : MvPolynomial (Fin n) L), f.IsHomogeneous d → 0 < d → d < n → ∃ x : Fin n → L, x ≠ 0 ∧ MvPolynomial.eval x f = 0) := by
  first | exact @GlobalTheory.c_one_of_finite_extension | exact GlobalTheory.c_one_of_finite_extension | (intros; apply GlobalTheory.c_one_of_finite_extension <;> assumption)
end _root_.GlobalTheory.T

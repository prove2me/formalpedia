-- Prove2me | solution 1 for GlobalTheory.T.semisimple_of_simple_sSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:24:29.338038+00:00
-- url     : https://prove2.me/submissions/75bba2b4-a590-4fa4-b0cc-e5a3fccb6a7b

import Mathlib
import Definitions.hex_72.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfSimpleSSup
import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfSimpleSSupStatement
import Theorems.hex_c3.hex_d7.Thm_GlobalTheory_isSS_of_sSup_irreducible_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k Γ V) (S : Set (Submodule k V)), (∀ U ∈ S, Stable ρ U ∧ ∀ U' : Submodule k V, U' ≤ U → Stable ρ U' → U' = ⊥ ∨ U' = U) → sSup S = ⊤ → IsSS ρ := by
  first | exact @GlobalTheory.isSS_of_sSup_irreducible_eq_top | exact GlobalTheory.isSS_of_sSup_irreducible_eq_top | (intros; apply GlobalTheory.isSS_of_sSup_irreducible_eq_top <;> assumption)
end _root_.GlobalTheory.T

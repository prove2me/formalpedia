-- Prove2me | solution 1 for GlobalTheory.T.exists_subalgebra_atPrime_fractions_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:32:44.640383+00:00
-- url     : https://prove2.me/submissions/1900c5e3-f4d8-4349-acd2-d21d99621e24

import Mathlib
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationSubalgebraFrac
import Definitions.hex_a3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationSubalgebraFracStatement
import Theorems.hex_5a.hex_ce.Thm_GlobalTheory_localization_subalgebra_frac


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
theorem _root_.solution : ∀ (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (Q : Ideal B) [Q.IsPrime] (C : Subalgebra R B), (∀ c ∈ C, ∀ t : B, t ∉ Q → t * c = 0 → ∃ s ∈ C, s ∉ Q ∧ s * c = 0) → ∃ V : Subalgebra R (Localization.AtPrime Q), (∀ x : Localization.AtPrime Q, x ∈ V ↔ ∃ a ∈ C, ∃ s ∈ C, s ∉ Q ∧ x * algebraMap B (Localization.AtPrime Q) s = algebraMap B (Localization.AtPrime Q) a) ∧ Nonempty (Localization.AtPrime (Q.comap (C.val : C →ₐ[R] B)) ≃ₐ[R] V) := by
  first | exact @GlobalTheory.localization_subalgebra_frac | exact GlobalTheory.localization_subalgebra_frac | (intros; apply GlobalTheory.localization_subalgebra_frac <;> assumption)
end _root_.GlobalTheory.T

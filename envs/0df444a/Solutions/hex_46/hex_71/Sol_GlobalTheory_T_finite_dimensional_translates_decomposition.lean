-- Prove2me | solution 1 for GlobalTheory.T.finite_dimensional_translates_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:26.529798+00:00
-- url     : https://prove2.me/submissions/ba1f7d74-fe71-40fe-99cb-ac9880c8328f

import Mathlib
import Definitions.hex_0e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalTranslatesDecomposition
import Mathlib
import Definitions.hex_df.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalTranslatesDecompositionStatement
import Theorems.hex_fe.hex_29.Thm_GlobalTheory_translates_span_finiteDimensional_of_double_coset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommGroup A] (Fn : A → ℂ) (Γ U S : Set A) (C : Finset A), (∀ γ ∈ Γ, ∀ t, Fn (γ * t) = Fn t) → (∀ u ∈ U, ∀ t, Fn (t * u) = Fn t) → (∀ t, ∃ γ ∈ Γ, ∃ c ∈ C, ∃ a ∈ S, ∃ u ∈ U, t = γ * c * a * u) → (∀ b : A, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun a : S => fun a' : S => Fn (b * a' * a)))) → FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun s : A => fun t => Fn (t * s))) := by
  first | exact @GlobalTheory.translates_span_finiteDimensional_of_double_coset | exact GlobalTheory.translates_span_finiteDimensional_of_double_coset | (intros; apply GlobalTheory.translates_span_finiteDimensional_of_double_coset <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.T.exists_algHom_extend_ringHom_of_span_eq_top_of_finrank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:30:45.169658+00:00
-- url     : https://prove2.me/submissions/73a354d7-83c6-49fd-8e3a-de7732a911d7

import Mathlib
import Definitions.hex_48.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtendsAlgHomOfSpanOfFinrankEq
import Mathlib
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtendsAlgHomOfSpanOfFinrankEqStatement
import Theorems.hex_c0.hex_4d.Thm_GlobalTheory_ringHom_extends_algHom_of_span_of_finrank_eq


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
theorem _root_.solution : ∀ (O : Type) [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O] (A : Type) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] (B : Type) [Ring B] [Algebra ℂ B] (φ : O →+* A) (ρ : O →+* B), Submodule.span ℂ (Set.range φ) = ⊤ → Module.finrank ℂ A = Module.finrank ℤ O → ∃ σ : A →ₐ[ℂ] B, ∀ x, σ (φ x) = ρ x := by
  first | exact @GlobalTheory.ringHom_extends_algHom_of_span_of_finrank_eq | exact GlobalTheory.ringHom_extends_algHom_of_span_of_finrank_eq | (intros; apply GlobalTheory.ringHom_extends_algHom_of_span_of_finrank_eq <;> assumption)
end _root_.GlobalTheory.T

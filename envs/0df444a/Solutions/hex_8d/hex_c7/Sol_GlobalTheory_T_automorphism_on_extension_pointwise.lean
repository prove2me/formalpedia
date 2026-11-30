-- Prove2me | solution 1 for GlobalTheory.T.automorphism_on_extension_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:31:53.971011+00:00
-- url     : https://prove2.me/submissions/853c312c-8a45-463c-8cd3-a1f24ac24af5

import Mathlib
import Definitions.hex_90.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphismOnExtensionPointwise
import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphismOnExtensionPointwiseStatement
import Theorems.hex_7a.hex_b4.Thm_GlobalTheory_exists_algEquiv_apply_eq_of_fixes_preimage_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω L K : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [Field L] [IsAlgClosed L] [Field K] [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L] (j : Ω →+* L) (s : Ω ≃ₐ[ℚ] Ω), (∀ a : Ω, j a ∈ Set.range (algebraMap K L) → s a = a) → ∀ x : Ω, ∃ g : L ≃ₐ[K] L, g (j x) = j (s x) := by
  first | exact @GlobalTheory.exists_algEquiv_apply_eq_of_fixes_preimage_base | exact GlobalTheory.exists_algEquiv_apply_eq_of_fixes_preimage_base | (intros; apply GlobalTheory.exists_algEquiv_apply_eq_of_fixes_preimage_base <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.T.exists_int_exponent_congr_cyclotomicCharacter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:24:31.488628+00:00
-- url     : https://prove2.me/submissions/3f624d14-a56e-4841-90a6-307f7fc74733

import Mathlib
import Definitions.hex_00.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntExponentCongrCyclotomicCharacter
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_6f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntExponentCongrCyclotomicCharacterStatement
import Theorems.hex_cd.hex_0a.Thm_GlobalTheory_KZ_exists_int_exponent_cyclotomic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (s : Ω ≃ₐ[ℚ] Ω) (n M : ℕ), 0 < M → l ^ n ∣ M → ∃ e : ℤ, (∀ ζ : Ω, IsPrimitiveRoot ζ M → s ζ = ζ ^ e) ∧ (e : ℤ_[l]) - (cyclotomicCharacter Ω l s.toRingEquiv : ℤ_[l]) ∈ (idl l) ^ n := by
  first | exact @GlobalTheory.KZ.exists_int_exponent_cyclotomic | exact GlobalTheory.KZ.exists_int_exponent_cyclotomic | (intros; apply GlobalTheory.KZ.exists_int_exponent_cyclotomic <;> assumption)
end _root_.GlobalTheory.T

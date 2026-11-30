-- Prove2me | solution 1 for GlobalTheory.CMVal.heckeL_ne_zero_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:59:33.549519+00:00
-- url     : https://prove2.me/submissions/94fe149e-b5c2-487a-863f-a9f69167c0b2

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLNeZeroNat
import Theorems.hex_3d.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_ne_zero_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal
namespace GlobalTheory.CMVal
theorem _root_.solution : (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ) (m : I → ℤ) (χ : HChar E), IsCMType φ → IsUnitary χ → HasInf χ φ m → (∃ i, m i ≠ 0) → ∃ Λ, IsHeckeL χ Λ) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ), IsCMType φ → ∀ (m : I → ℤ) (χ : HChar E) (Λ : ℂ → ℂ) (s : ℕ), IsUnitary χ → HasInf χ φ m → (∀ i, 0 < m i) → IsHeckeL χ Λ → 1 ≤ s → Λ s ≠ 0 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hu _ _ hΛ hs => hΛ.ne_zero_nat hu hs
end GlobalTheory.CMVal

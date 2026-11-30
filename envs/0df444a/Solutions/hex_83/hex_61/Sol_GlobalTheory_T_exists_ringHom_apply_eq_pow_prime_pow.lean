-- Prove2me | solution 1 for GlobalTheory.T.exists_ringHom_apply_eq_pow_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:39:09.990008+00:00
-- url     : https://prove2.me/submissions/fe33776b-a185-4f88-8f5a-e3a3d81aa08b

import Mathlib
import Definitions.hex_04.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomApplyEqPowOfPowPowEqSelf
import Mathlib
import Definitions.hex_dc.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomApplyEqPowOfPowPowEqSelfStatement
import Theorems.hex_be.hex_0f.Thm_GlobalTheory_ringHom_apply_eq_pow_of_pow_pow_eq_self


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
theorem _root_.solution : ∀ {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (τ : k →+* k) (N : ℕ), 0 < N → ∀ (z : k), z ^ p ^ N = z → ∃ e : ℕ, τ z = z ^ p ^ e := by
  first | exact @GlobalTheory.ringHom_apply_eq_pow_of_pow_pow_eq_self | exact GlobalTheory.ringHom_apply_eq_pow_of_pow_pow_eq_self | (intros; apply GlobalTheory.ringHom_apply_eq_pow_of_pow_pow_eq_self <;> assumption)
end _root_.GlobalTheory.T

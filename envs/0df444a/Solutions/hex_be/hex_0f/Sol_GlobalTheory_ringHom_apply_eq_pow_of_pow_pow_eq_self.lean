-- Prove2me | solution 1 for GlobalTheory.ringHom_apply_eq_pow_of_pow_pow_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:30:09.892829+00:00
-- url     : https://prove2.me/submissions/18911ea9-1753-4047-b1a4-42f1e615a496

import Mathlib
import Definitions.hex_5c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomApplyEqPow
import Definitions.hex_04.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomApplyEqPowOfPowPowEqSelf
import Theorems.hex_ba.hex_8d.Thm_GlobalTheory_FixedOfPower_ringHom_apply_eq_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial
namespace GlobalTheory
theorem _root_.solution :
    ∀ {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (τ : k →+* k) (N : ℕ), 0 < N →
      ∀ (z : k), z ^ p ^ N = z → ∃ e : ℕ, τ z = z ^ p ^ e := by
  first
  | exact @_root_.GlobalTheory.FixedOfPower.ringHom_apply_eq_pow
  | exact _root_.GlobalTheory.FixedOfPower.ringHom_apply_eq_pow
  | (apply _root_.GlobalTheory.FixedOfPower.ringHom_apply_eq_pow <;> assumption)
  | (intros; apply _root_.GlobalTheory.FixedOfPower.ringHom_apply_eq_pow <;> assumption)
  | (intros; apply @_root_.GlobalTheory.FixedOfPower.ringHom_apply_eq_pow <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.FixedOfPower.ringHom_apply_eq_pow ..)
end GlobalTheory

-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.two_le_of_card_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:48:19.941399+00:00
-- url     : https://prove2.me/submissions/c42adb54-76fc-4883-802c-7f76e3eb8f22

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.FiniteOrders
variable {K : Type*} [Field K] [StarRing K]
namespace GlobalTheory.FiniteOrders
theorem _root_.solution {K : Type*} [Field K] [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2) :
    2 ≤ q := by
  have : 1 < Nat.card K := Finite.one_lt_card
  rw [hq] at this
  by_contra h
  have : q ≤ 1 := by omega
  interval_cases q <;> omega
end GlobalTheory.FiniteOrders

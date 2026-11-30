-- Prove2me | solution 1 for GlobalTheory.FiniteOrders.sphereCard_succ_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:39.662249+00:00
-- url     : https://prove2.me/submissions/1595310d-7c86-4710-aa5c-208d08612ddb

import Mathlib
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Theorems.hex_bc.hex_33.Thm_GlobalTheory_FiniteOrders_two_le_of_card_eq_sq
import Theorems.hex_b8.hex_91.Thm_GlobalTheory_FiniteOrders_sphereCard_formula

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
theorem _root_.solution [Finite K] {q : ℕ} (hq : Nat.card K = q ^ 2)
    (hs : ∃ a : K, star a ≠ a) (n : ℕ) :
    (sphereCard K (n + 1) 1 : ℤ) = q ^ n * (q ^ (n + 1) - (-1) ^ (n + 1)) := by
  have h := (sphereCard_formula hq hs (n + 1)).1
  have hq2 := two_le_of_card_eq_sq hq
  have : (q : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ this
  rw [h]; ring
end GlobalTheory.FiniteOrders

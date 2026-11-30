-- Prove2me | solution 1 for GlobalTheory.HookSchur.rem_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:15:04.712841+00:00
-- url     : https://prove2.me/submissions/83c47b03-fe97-4b92-aa8c-67621eee1c0d

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatio
import Theorems.hex_04.hex_9b.Thm_GlobalTheory_HookSchur_hs_succ
import Theorems.hex_70.hex_29.Thm_GlobalTheory_HookSchur_hs_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.HookSchur
variable {R : Type} [CommRing R] (x : ℕ → R)
namespace GlobalTheory.HookSchur
theorem _root_.solution (N a : ℕ) (y : R) :
    rem x (N + 1) (a + 1) y = x N * rem x (N + 1) a y + (y - x N) * rem x N (a + 1) y := by
  have h1 : y * rem x N (a + 1) y =
      ∑ r ∈ range (N + 1), (-1) ^ r * hs x N (a + 1) r * y ^ (N + 1 - 1 - r) := by
    rw [sum_range_succ, hs_eq_zero x N a N le_rfl, rem, mul_sum]
    simp only [mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun r hr => ?_
    have : N + 1 - 1 - r = (N - 1 - r) + 1 := by have := mem_range.1 hr; omega
    rw [this]; ring
  have h2 : -(x N * rem x N (a + 1) y) = ∑ r ∈ range (N + 1),
      (-1) ^ r * (if r = 0 then 0 else x N * hs x N (a + 1) (r - 1)) * y ^ (N + 1 - 1 - r) := by
    rw [sum_range_succ', rem, mul_sum, ← sum_neg_distrib]
    simp only [if_true, mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun r hr => ?_
    have : N + 1 - 1 - (r + 1) = (N - 1 - r) := by omega
    rw [this, if_neg (Nat.succ_ne_zero r), Nat.add_sub_cancel]; ring
  rw [sub_mul, sub_eq_add_neg, h1, h2, rem, rem, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [hs_succ]; ring
end GlobalTheory.HookSchur

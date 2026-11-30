-- Prove2me | solution 1 for GlobalTheory.HookSchur.rem_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:29:24.677054+00:00
-- url     : https://prove2.me/submissions/c0ce7a2d-cb03-4354-a1c0-33f9dd9ad185

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatio
import Theorems.hex_53.hex_52.Thm_GlobalTheory_HookSchur_rem_succ
import Theorems.hex_6b.hex_05.Thm_GlobalTheory_HookSchur_rem_zero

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
theorem _root_.solution (N : ℕ) : ∀ a i, i < N → rem x N a (x i) = x i ^ (N - 1 + a) := by
  induction N with
  | zero => intro a i hi; omega
  | succ N ih =>
    intro a i hi
    induction a with
    | zero => rw [rem_zero]; simp
    | succ a iha =>
      rw [rem_succ, iha]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · rw [ih _ _ h]
        have e1 : N - 1 + (a + 1) = N + a := by omega
        have e2 : N + 1 - 1 + a = N + a := by omega
        have e3 : N + 1 - 1 + (a + 1) = N + a + 1 := by omega
        rw [e1, e2, e3]; ring
      · subst h
        rw [sub_self, zero_mul, add_zero, ← add_assoc, pow_succ]; ring
end GlobalTheory.HookSchur

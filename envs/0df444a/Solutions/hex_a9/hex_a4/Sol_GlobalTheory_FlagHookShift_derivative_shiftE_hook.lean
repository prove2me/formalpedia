-- Prove2me | solution 1 for GlobalTheory.FlagHookShift.derivative_shiftE_hook
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:21.771344+00:00
-- url     : https://prove2.me/submissions/707324a7-f30e-4d8d-afd8-47657ba71962

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
import Theorems.hex_a2.hex_b8.Thm_GlobalTheory_FlagHookShift_derivative_shiftE
import Theorems.hex_e2.hex_8a.Thm_GlobalTheory_FlagHookShift_lower_hook_zero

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
open GlobalTheory GlobalTheory.FlagHookShift
namespace GlobalTheory.FlagHookShift
theorem _root_.solution {N k r : ℕ} (hr : r < k) (hk : k ≤ N) :
    Polynomial.derivative (shiftE (hookRho N k r)) =
      shiftE (hookRho N (k - 1) r) + if r = 0 then 0 else shiftE (hookRho N (k - 1) (r - 1)) := by
  rw [derivative_shiftE]
  have hN : 0 < N := by omega
  have hrN : r < N := by omega
  have e0 : (if hookRho N k r ⟨0, hN⟩ = 0 then 0
      else shiftE (Function.update (hookRho N k r) ⟨0, hN⟩ (hookRho N k r ⟨0, hN⟩ - 1))) =
      shiftE (hookRho N (k - 1) r) := by
    rw [if_neg (by simp only [hookRho]; simp; omega)]
    congr 1
    funext c
    by_cases hc : c = ⟨0, hN⟩
    · subst hc
      rw [Function.update_self]
      simp only [hookRho, if_true]
      omega
    · rw [Function.update_of_ne hc]
      have : (c : ℕ) ≠ 0 := fun e => hc (Fin.ext e)
      simp [hookRho, this]
  have hz : ∀ c : Fin N, c ≠ ⟨0, hN⟩ → c ≠ ⟨r, hrN⟩ → (if hookRho N k r c = 0 then 0
      else shiftE (Function.update (hookRho N k r) c (hookRho N k r c - 1))) = 0 := by
    intro c h0 h1
    have := c.2
    rcases lower_hook_zero (k := k) (r := r) c (fun e => h0 (Fin.ext e))
      (fun e => h1 (Fin.ext e)) with h | h
    · exact h
    · omega
  by_cases h : r = 0
  · rw [if_pos h, add_zero, Finset.sum_eq_single ⟨0, hN⟩, e0]
    · intro c _ hc
      exact hz c hc (by subst h; exact hc)
    · simp
  · rw [if_neg h, Finset.sum_eq_add (⟨0, hN⟩ : Fin N) ⟨r, hrN⟩, e0]
    · congr 1
      rw [if_neg (by simp [hookRho, h])]
      congr 1
      funext c
      by_cases hc : c = ⟨r, hrN⟩
      · subst hc
        rw [Function.update_self]
        simp only [hookRho]
        split_ifs <;> first | contradiction | omega
      · rw [Function.update_of_ne hc]
        have : (c : ℕ) ≠ r := fun e => hc (Fin.ext e)
        simp only [hookRho]
        split_ifs <;> first | contradiction | omega
    · intro e; exact h (congrArg Fin.val e).symm
    · intro c _ hc
      exact hz c hc.1 hc.2
    · simp
    · simp
end GlobalTheory.FlagHookShift

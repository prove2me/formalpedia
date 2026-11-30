-- Prove2me | solution 1 for GlobalTheory.FlagHook.HookPow.altCoeff_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:02:19.667449+00:00
-- url     : https://prove2.me/submissions/cdbe7ef8-950f-44fc-a2b8-0db58d935003

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSum
import Theorems.hex_36.hex_b8.Thm_GlobalTheory_FlagHook_HookPow_altCoeff_perm_one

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
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.HookPow
namespace GlobalTheory.FlagHook.HookPow
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (n : ι → Fin N → ℕ)
    (τ : ι) (a b : Fin N) (hab : a ≠ b) (h : n τ a = n τ b) (P : MvPolynomial (ι × Fin N) ℝ) :
    altCoeff n P = 0 := by
  have h1 := altCoeff_perm_one n τ (Equiv.swap a b) P
  have h2 : (fun c => n τ (Equiv.swap a b c)) = n τ := by
    funext c
    rw [Equiv.swap_apply_def]
    split_ifs with h3 h4
    · rw [h3, h]
    · rw [h4, h]
    · rfl
  rw [h2, Function.update_eq_self, Equiv.Perm.sign_swap hab] at h1
  simp at h1
  linarith
end GlobalTheory.FlagHook.HookPow

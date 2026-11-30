-- Prove2me | solution 1 for GlobalTheory.HookKill.up_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:46.93286+00:00
-- url     : https://prove2.me/submissions/a1ec6d6e-9a7f-47fb-99d0-80f31b3e2149

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther
import Theorems.hex_71.hex_4f.Thm_GlobalTheory_HookKill_alt_swap
import Theorems.hex_e8.hex_6f.Thm_GlobalTheory_HookKill_alt_zero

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
open GlobalTheory GlobalTheory.HookKill
variable {N : ℕ} (B : (Fin N → ℕ) → ℝ)
  (hB : ∀ (m : Fin N → ℕ) (π : Equiv.Perm (Fin N)), B (m ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * B m)
include hB
namespace GlobalTheory.HookKill
theorem _root_.solution (k k' : ℕ) (hkN : k ≤ N) (hk' : 1 ≤ k') (hne : k' ≠ k) :
    (∑ i : Fin N, ∑ c : Fin N, if k' ≤ Function.update (rho N) i (rho N i + k) c then
      B (Function.update (Function.update (rho N) i (rho N i + k)) c
        (Function.update (rho N) i (rho N i + k) c - k')) else 0) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hc := c.2
  by_cases h : (c : ℕ) + k' < N
  · have hd : (⟨c + k', h⟩ : Fin N) ≠ c := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hr : rho N c = N - 1 - c := rfl
    have hr' : rho N ⟨c + k', h⟩ = N - 1 - (c + k') := rfl
    rw [Finset.sum_eq_add c ⟨c + k', h⟩ hd.symm]
    · rw [Function.update_self, Function.update_of_ne hd.symm, if_pos (by omega), if_pos (by omega),
        Function.update_idem]
      have := alt_swap B hB (Function.update (rho N) c (rho N c + k - k')) hd
      have h5 : Function.update (rho N) c (rho N c + k - k') ∘ Equiv.swap ⟨c + k', h⟩ c
          = Function.update (Function.update (rho N) ⟨c + k', h⟩ (rho N ⟨c + k', h⟩ + k)) c
            (rho N c - k') := by
        funext j
        simp only [Function.comp, Equiv.swap_apply_def]
        split_ifs with h1 h2
        · subst h1
          rw [Function.update_self, Function.update_of_ne hd, Function.update_self]
          omega
        · subst h2
          rw [Function.update_self, Function.update_of_ne hd]
          omega
        · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
      rw [h5] at this
      linarith
    · intro i _ hi
      split_ifs with h6
      · refine alt_zero B hB _ hd ?_
        rw [Function.update_of_ne hd, Function.update_of_ne hi.2.symm, Function.update_self,
          Function.update_of_ne hi.1.symm]
        omega
      · rfl
    · simp
    · simp
  · have hr : rho N c = N - 1 - c := rfl
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h6
    · by_cases hi : c = i
      · subst hi
        rw [Function.update_self] at h6
        rw [Function.update_idem, Function.update_self]
        have hd : (⟨c + k' - k, by omega⟩ : Fin N) ≠ c := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        refine alt_zero B hB _ hd ?_
        rw [Function.update_of_ne hd, Function.update_self]
        simp only [rho]
        omega
      · rw [Function.update_of_ne hi] at h6
        omega
    · rfl
end GlobalTheory.HookKill

-- Prove2me | solution 1 for GlobalTheory.HookKill.down_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:36.202266+00:00
-- url     : https://prove2.me/submissions/58f1283d-4ad1-44b0-9b62-4d0fa5839d43

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther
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
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) :
    (∑ c : Fin N, if k ≤ rho N c then B (Function.update (rho N) c (rho N c - k)) else 0) = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with h
  · have hc := c.2
    simp only [rho] at h
    have hne : (⟨c + k, by omega⟩ : Fin N) ≠ c := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    refine alt_zero B hB _ hne ?_
    rw [Function.update_of_ne hne]
    simp only [Function.update_self, rho]
    omega
  · rfl
end GlobalTheory.HookKill

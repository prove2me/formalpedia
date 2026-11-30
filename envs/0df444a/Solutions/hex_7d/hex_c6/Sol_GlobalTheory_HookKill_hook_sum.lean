-- Prove2me | solution 1 for GlobalTheory.HookKill.hook_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:42.139996+00:00
-- url     : https://prove2.me/submissions/b2f8fdf6-23ee-46d6-97cf-fcaea3edd4ef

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
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∑ r ∈ range k, (-1 : ℝ) ^ r * B (hookRho N k r)
      = ∑ i : Fin N, B (Function.update (rho N) i (rho N i + k)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h1 : ∀ i : Fin (M + 1), B (Function.update (rho (M + 1)) i (rho (M + 1) i + k))
      = if (i : ℕ) < k then (-1 : ℝ) ^ (i : ℕ) * B (hookRho (M + 1) k i) else 0 := by
    intro i
    have hi := i.2
    split_ifs with h
    · have : Function.update (rho (M + 1)) i (rho (M + 1) i + k)
          = hookRho (M + 1) k i ∘ Fin.cycleRange i := by
        funext j
        have hj := j.2
        rcases lt_trichotomy j i with hji | hji | hji
        · have h3 : ((Fin.cycleRange i j : Fin (M + 1)) : ℕ) = j + 1 := Fin.coe_cycleRange_of_lt hji
          have h4 : (j : ℕ) < i := hji
          rw [Function.update_of_ne hji.ne]
          simp only [Function.comp, hookRho, rho, h3]
          rw [if_neg (Nat.succ_ne_zero _), if_pos (show (j : ℕ) + 1 ≤ i from h4)]
          omega
        · subst hji
          simp only [Function.comp, hookRho, rho, Fin.cycleRange_self, Function.update_self]
          simp
          omega
        · have h4 : (i : ℕ) < j := hji
          rw [Function.update_of_ne hji.ne']
          simp only [Function.comp, hookRho, rho, Fin.cycleRange_of_gt hji]
          split_ifs <;> omega
      rw [this, hB, Fin.sign_cycleRange]
      simp
    · have hne : (⟨i - k, by omega⟩ : Fin (M + 1)) ≠ i := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      refine alt_zero B hB _ hne ?_
      rw [Function.update_of_ne hne]
      simp only [Function.update_self, rho]
      omega
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then (-1 : ℝ) ^ i * B (hookRho (M + 1) k i) else 0),
    ← Finset.sum_filter]
  congr 1
  ext r
  simp only [mem_range, mem_filter]
  omega
end GlobalTheory.HookKill

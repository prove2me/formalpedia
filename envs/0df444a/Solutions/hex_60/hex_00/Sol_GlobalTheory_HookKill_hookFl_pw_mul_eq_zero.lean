-- Prove2me | solution 1 for GlobalTheory.HookKill.hookFl_pw_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:18:18.063216+00:00
-- url     : https://prove2.me/submissions/ea738600-9beb-4594-87f9-1becbbcdc507

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther
import Theorems.hex_11.hex_f7.Thm_GlobalTheory_HookKill_altCoeff_update_perm
import Theorems.hex_8b.hex_6a.Thm_GlobalTheory_HookKill_altCoeff_pw_mul
import Theorems.hex_5d.hex_76.Thm_GlobalTheory_HookKill_down_rho
import Theorems.hex_7d.hex_c6.Thm_GlobalTheory_HookKill_hook_sum
import Theorems.hex_71.hex_12.Thm_GlobalTheory_HookKill_up_down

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
namespace GlobalTheory.HookKill
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (τ τ'' : ι) (k k' : ℕ)
    (G : MvPolynomial (ι × Fin N) ℝ) (hk : 1 ≤ k) (hkN : k ≤ N) (hk' : 1 ≤ k')
    (hne : (τ'', k') ≠ (τ, k)) : hookFl τ k (pw N τ'' k' * G) = 0 := by
  unfold hookFl
  refine mul_eq_zero_of_right _ ?_
  by_cases hτ : τ'' = τ
  · subst hτ
    have hkk : k' ≠ k := fun h => hne (by rw [h])
    have h1 : ∀ r, (fun τ' => if τ' = τ'' then hookRho N k r else rho N)
        = Function.update (fun _ => rho N) τ'' (hookRho N k r) := by
      intro r; funext t; simp [Function.update_apply]
    simp only [h1]
    rw [hook_sum (fun m => altCoeff (Function.update (fun _ => rho N) τ'' m) (pw N τ'' k' * G))
      (fun m π => altCoeff_update_perm _ _ _ m π) k hk hkN]
    simp only [altCoeff_pw_mul]
    exact up_down (fun m => altCoeff (Function.update (fun _ => rho N) τ'' m) G)
      (fun m π => altCoeff_update_perm _ _ _ m π) k k' hkN hk' hkk
  · refine Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_
    have h1 : (fun τ' => if τ' = τ then hookRho N k r else rho N)
        = Function.update (fun τ' => if τ' = τ then hookRho N k r else rho N) τ'' (rho N) := by
      funext t
      by_cases ht : t = τ''
      · subst ht; simp [hτ]
      · simp [ht]
    rw [h1, altCoeff_pw_mul]
    exact down_rho (fun m => altCoeff
      (Function.update (fun τ' => if τ' = τ then hookRho N k r else rho N) τ'' m) G)
      (fun m π => altCoeff_update_perm _ _ _ m π) k' hk'
end GlobalTheory.HookKill

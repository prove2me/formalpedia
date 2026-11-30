-- Prove2me | solution 1 for GlobalTheory.FlagHookShift.derivative_shiftE_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:25.160803+00:00
-- url     : https://prove2.me/submissions/6b421815-e7a9-4ebb-8c2b-582b6d11a44b

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
import Theorems.hex_4d.hex_83.Thm_GlobalTheory_FlagHookShift_shiftE_eq_zero
import Theorems.hex_a2.hex_b8.Thm_GlobalTheory_FlagHookShift_derivative_shiftE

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
theorem _root_.solution (N : ℕ) : Polynomial.derivative (shiftE (rho N)) = 0 := by
  rw [derivative_shiftE]
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with h
  · rfl
  · simp only [rho] at h
    have hc : (c : ℕ) + 1 < N := by omega
    have hne : (⟨c + 1, hc⟩ : Fin N) ≠ c := by
      intro e; have := congrArg Fin.val e; simp at this
    apply shiftE_eq_zero _ hne
    rw [Function.update_self, Function.update_of_ne hne]
    simp only [rho]
    omega
end GlobalTheory.FlagHookShift

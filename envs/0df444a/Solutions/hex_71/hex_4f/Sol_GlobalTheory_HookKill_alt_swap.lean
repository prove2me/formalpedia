-- Prove2me | solution 1 for GlobalTheory.HookKill.alt_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:00.652297+00:00
-- url     : https://prove2.me/submissions/95385014-707d-48b6-9e20-1f1cd2ae1cbb

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther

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
theorem _root_.solution (m : Fin N → ℕ) {a b : Fin N} (hab : a ≠ b) :
    B (m ∘ Equiv.swap a b) = - B m := by
  rw [hB, Equiv.Perm.sign_swap hab]; simp
end GlobalTheory.HookKill

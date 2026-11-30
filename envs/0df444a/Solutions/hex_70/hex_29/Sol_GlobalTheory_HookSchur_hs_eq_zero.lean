-- Prove2me | solution 1 for GlobalTheory.HookSchur.hs_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:24.837984+00:00
-- url     : https://prove2.me/submissions/14b16203-0c3c-4c97-9819-64f4718edabd

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatio
import Theorems.hex_70.hex_a0.Thm_GlobalTheory_HookSchur_hs_zero_length
import Theorems.hex_8d.hex_82.Thm_GlobalTheory_HookSchur_hs_zero_variables
import Theorems.hex_04.hex_9b.Thm_GlobalTheory_HookSchur_hs_succ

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
theorem _root_.solution (N : ℕ) : ∀ a r, N ≤ r → hs x N (a + 1) r = 0 := by
  induction N with
  | zero => intro a r _; exact hs_zero_variables x a r
  | succ N ih =>
    intro a r hr
    have hr0 : r ≠ 0 := by omega
    induction a with
    | zero => rw [hs_succ, hs_zero_length, ih _ _ (by omega), ih _ (r - 1) (by omega)]; simp [hr0]
    | succ a iha => rw [hs_succ, iha, ih _ _ (by omega), ih _ (r - 1) (by omega)]; simp
end GlobalTheory.HookSchur

-- Prove2me | solution 1 for GlobalTheory.HookSchur.hs_induct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:26.398469+00:00
-- url     : https://prove2.me/submissions/0911a62b-2522-44f8-a15f-b2476f49a0fb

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
theorem _root_.solution (P : ℕ → R → Prop) (h0 : ∀ d, P d 0) (h1 : P 0 1)
    (hadd : ∀ d p q, P d p → P d q → P d (p + q)) (hmul : ∀ d i p, P d p → P (d + 1) (x i * p))
    (N : ℕ) : ∀ a r, P (a + r) (hs x N a r) := by
  have base : ∀ N r, P (0 + r) (hs x N 0 r) := by
    intro N r
    rw [hs_zero_length]
    split_ifs with h
    · subst h; exact h1
    · exact h0 _
  induction N with
  | zero =>
    intro a r
    cases a with
    | zero => exact base _ _
    | succ a => rw [hs_zero_variables]; exact h0 _
  | succ N ih =>
    intro a r
    induction a with
    | zero => exact base _ _
    | succ a iha =>
      rw [hs_succ]
      refine hadd _ _ _ (hadd _ _ _ ?_ (ih _ _)) ?_
      · have e : a + 1 + r = a + r + 1 := by omega
        rw [e]; exact hmul _ _ _ iha
      · split_ifs with h
        · exact h0 _
        · have e : a + 1 + r = a + 1 + (r - 1) + 1 := by omega
          rw [e]; exact hmul _ _ _ (ih _ _)
end GlobalTheory.HookSchur

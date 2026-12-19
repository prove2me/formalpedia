-- Prove2me | solution 1 for MixedPB.theorem_1_null_ejr_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:15:04.248072+00:00
-- url     : https://prove2.me/submissions/3b033b11-71c5-4e4a-a6e9-9c589ed3274b

import Theorems.hex_38.hex_57.Thm_MixedPB_theorem_1_null_ejr_plus
import Theorems.hex_2b.hex_80.Thm_MixedPB_ejr_plus_k_one_iff_and_antitone
import Theorems.hex_22.hex_d6.Thm_MixedPB_alpha_budget_ejr_plus_k_implies_ejr_k

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hnull : IsNullPayment π)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    ∀ k : ℕ, 1 ≤ k → EJRPlusK I α k final ∧ EJRk I α k final := by
  intro k hk
  have h1 : EJRPlusK I α 1 final :=
    (ejr_plus_k_one_iff_and_antitone I α α 1 1 final).1.2
      (theorem_1_null_ejr_plus I rules budgets initial final R B_MES α
        pre mesOut π b hmix hstage hshare hprofile hnull hmes)
  have hk' : EJRPlusK I α k final :=
    (ejr_plus_k_one_iff_and_antitone I α α 1 k final).2 hk le_rfl h1
  exact ⟨hk', alpha_budget_ejr_plus_k_implies_ejr_k I α k final hk'⟩

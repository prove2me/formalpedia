-- Prove2me | solution 1 for MixedPB.theorem_2_value_based_ejr_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:13:13.902641+00:00
-- url     : https://prove2.me/submissions/34da5ea1-4355-4d3c-9dc8-c79c4a461c9b

import Theorems.hex_bc.hex_ae.Thm_MixedPB_theorem_2_without_share_hypothesis
import Theorems.hex_2b.hex_80.Thm_MixedPB_ejr_plus_k_one_iff_and_antitone
import Theorems.hex_22.hex_d6.Thm_MixedPB_alpha_budget_ejr_plus_k_implies_ejr_k

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV vstar : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hvalue : IsValueBasedPayment I I.cost B_MES pre π vstar)
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    ∀ k : ℕ, 1 ≤ k → EJRPlusK I αV k final ∧ EJRk I αV k final := by
  intro k hk
  have h1 : EJRPlusK I αV 1 final :=
    (ejr_plus_k_one_iff_and_antitone I αV αV 1 1 final).1.2
      (theorem_2_without_share_hypothesis I rules budgets initial final R B_MES α αV vstar
        pre mesOut π b hmix hstage hshare hprofile hvalue hmin hmes)
  have hk' : EJRPlusK I αV k final :=
    (ejr_plus_k_one_iff_and_antitone I αV αV 1 k final).2 hk le_rfl h1
  exact ⟨hk', alpha_budget_ejr_plus_k_implies_ejr_k I αV k final hk'⟩

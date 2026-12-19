-- Prove2me | solution 1 for MixedPB.equal_split_strong_ejr_plus_of_voter_thresholds_le_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:02:45.275069+00:00
-- url     : https://prove2.me/submissions/0b8b10d6-5356-4850-93e2-43e638abde7e

import Theorems.hex_5b.hex_e9.Thm_MixedPB_theorem_5_dominated_payments_without_share_hypothesis
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αE : ℝ)
    (pre mesOut : Finset P) (π b w : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hES : IsEqualSplitPayment I pre π)
    (hw : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre p ∧
          projectValue I G.μ p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre q →
          projectValue I G.μ q ≤ w i))
    (hle : ∀ i, ∀ q ∈ pre ∩ I.approvals i, w i ≤ projectValue I G.μ q)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsMESOutcome I G.μ pre b mesOut) :
    StrongEJRPlus I G αE final := by
  classical
  have hvpos : ∀ q, 0 < projectValue I G.μ q := by
    intro q
    unfold projectValue
    have h1 : (0 : ℝ) < ((supporters I q).card : ℝ) := by
      exact_mod_cast (I.support_nonempty q).card_pos
    have := G.positive q; have := I.cost_pos q
    positivity
  have hmv : ∀ q, G.μ q / projectValue I G.μ q = I.cost q / ((supporters I q).card : ℝ) := by
    intro q
    unfold projectValue
    have h1 : (0 : ℝ) < ((supporters I q).card : ℝ) := by
      exact_mod_cast (I.support_nonempty q).card_pos
    have := G.positive q; have := I.cost_pos q
    field_simp
  set x : Fin n → P → ℝ := fun i q =>
    if q ∈ pre ∩ I.approvals i then G.μ q / projectValue I G.μ q else 0 with hxdef
  have hx : ∀ i q, 0 ≤ x i q ∧ x i q ≤ G.μ q / max (projectValue I G.μ q) (w i) := by
    intro i q
    simp only [hxdef]
    split_ifs with hq
    · refine ⟨div_nonneg (G.positive q).le (hvpos q).le, ?_⟩
      rw [max_eq_left (hle i q hq)]
    · exact ⟨le_rfl, div_nonneg (G.positive q).le ((hvpos q).le.trans (le_max_left _ _))⟩
  have hπ : π = fun i => ∑ q ∈ pre ∩ I.approvals i, x i q := by
    rw [hES]
    funext i
    unfold equalSplitPayment
    apply Finset.sum_congr rfl
    intro q hq
    simp only [hxdef, if_pos hq, hmv]
  exact theorem_5_dominated_payments_without_share_hypothesis I G rules budgets initial final R
    B_MES α αE pre mesOut π b w hmix hstage hshare hprofile hw x hx hπ hmin hmes

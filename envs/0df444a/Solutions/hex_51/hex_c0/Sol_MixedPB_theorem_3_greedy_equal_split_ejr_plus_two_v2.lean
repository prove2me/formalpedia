-- Prove2me | solution 1 for MixedPB.theorem_3_greedy_equal_split_ejr_plus_two_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:54:50.195084+00:00
-- url     : https://prove2.me/submissions/6f91f39d-bc73-4203-8ebb-ee6ab4d3bd72

import Theorems.hex_bc.hex_ae.Thm_MixedPB_theorem_2_without_share_hypothesis
import Theorems.hex_bf.hex_eb.Thm_MixedPB_threshold_value_exists
import Theorems.hex_c5.hex_87.Thm_MixedPB_equal_split_eq_value_based_of_greedy_early_stopping
import Theorems.hex_2b.hex_80.Thm_MixedPB_ejr_plus_k_one_iff_and_antitone
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB

theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (GreedyR MESR : VotingRule n P)
    (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
    (pre mesOut final : Finset P) (π b : Fin n → ℝ) (αE : ℝ)
    (hmix : IsMixedExecution I (GreedyR :: MESR :: later)
      (B_G :: B_MES :: laterBudgets) ∅ final)
    (hgreedyRule : GreedyR I B_G ∅ = pre)
    (hgreedy : IsGreedyOutcome I .earlyStopping B_G ∅ pre)
    (hmesRule : MESR I B_MES pre = mesOut)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre
      ((B_MES - costSet I pre) / I.budget) π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlusK I αE 2 final := by
  obtain ⟨vstar, hv⟩ := threshold_value_exists I I.cost B_MES pre
  have hvb : IsValueBasedPayment I I.cost B_MES pre π vstar := by
    refine ⟨I.cost_pos, hv, ?_⟩
    rw [equal_split_eq_value_based_of_greedy_early_stopping I B_G B_MES pre hgreedy vstar hv]
    exact hequal
  have hrun := hmix.2.2.2.2
  have hstage : HasStage I (GreedyR :: MESR :: later) (B_G :: B_MES :: laterBudgets) ∅ final
      MESR B_MES pre mesOut := by
    cases hrun with
    | cons _ _ _ _ _ T _ hT hrest =>
      cases hrest with
      | cons _ _ _ _ _ U _ hU hrest2 =>
        refine ⟨[GreedyR], later, [B_G], laterBudgets, rfl, rfl, ?_, ?_, ?_⟩
        · exact MixedRun.cons GreedyR B_G [] [] ∅ pre pre hgreedyRule.symm (MixedRun.nil pre)
        · exact hmesRule.symm
        · have hT' : T = pre := hT.trans hgreedyRule
          subst hT'
          have hU' : U = mesOut := hU.trans hmesRule
          subst hU'
          exact hrest2
  have h1 : EJRPlus I αE final :=
    theorem_2_without_share_hypothesis I _ _ ∅ final MESR B_MES _ αE vstar pre mesOut π b
      hmix hstage rfl hprofile hvb hmin hmes
  have hk := ejr_plus_k_one_iff_and_antitone I αE αE 1 2 final
  exact hk.2 (by norm_num) le_rfl (hk.1.2 h1)

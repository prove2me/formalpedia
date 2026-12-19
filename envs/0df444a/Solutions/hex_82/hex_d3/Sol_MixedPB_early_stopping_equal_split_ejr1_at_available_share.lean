-- Prove2me | solution 1 for MixedPB.early_stopping_equal_split_ejr1_at_available_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:23:18.238133+00:00
-- url     : https://prove2.me/submissions/0333df7e-5c8f-4308-8d45-0b36837e8b9f

import Theorems.hex_bc.hex_ae.Thm_MixedPB_theorem_2_without_share_hypothesis
import Theorems.hex_bf.hex_eb.Thm_MixedPB_threshold_value_exists
import Theorems.hex_c5.hex_87.Thm_MixedPB_equal_split_eq_value_based_of_greedy_early_stopping
import Theorems.hex_2b.hex_80.Thm_MixedPB_ejr_plus_k_one_iff_and_antitone
import Theorems.hex_2a.hex_68.Thm_MixedPB_ejr_plus_implies_ejr1
import Theorems.hex_bf.hex_e5.Thm_MixedPB_observation_2_minimum_share_bounds
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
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
    EJRPlus I ((B_MES - costSet I pre) / I.budget) final ∧
      EJR1 I ((B_MES - costSet I pre) / I.budget) final := by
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
  have hE : EJRPlus I αE final :=
    theorem_2_without_share_hypothesis I _ _ ∅ final MESR B_MES _ αE vstar pre mesOut π b
      hmix hstage rfl hprofile hvb hmin hmes
  -- the available share is at most the minimum voter budget share (Observation 2)
  have hBpos := I.budget_pos
  have hbud : B_MES = costSet I pre + (B_MES - costSet I pre) / I.budget * I.budget := by
    field_simp; ring
  have hle : B_MES ≤ I.budget :=
    (hmix.2.1.2.1 B_MES (List.mem_cons_of_mem _ List.mem_cons_self)).2
  have hαE := (observation_2_minimum_share_bounds I pre B_MES _ αE π b hbud hle hprofile hmin).1
  have hk := ejr_plus_k_one_iff_and_antitone I αE ((B_MES - costSet I pre) / I.budget) 1 1 final
  have hα : EJRPlus I ((B_MES - costSet I pre) / I.budget) final :=
    (ejr_plus_k_one_iff_and_antitone I ((B_MES - costSet I pre) / I.budget) αE 1 1 final).1.1
      (hk.2 le_rfl hαE (hk.1.2 hE))
  exact ⟨hα, ejr_plus_implies_ejr1 I _ final hα⟩

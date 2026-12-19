-- Prove2me | solution 1 for MixedPB.corollary_2_null_and_value_based_parts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:19:54.793927+00:00
-- url     : https://prove2.me/submissions/57272593-44f4-4cf8-9b5e-c6cea6ae2b9a

import Theorems.hex_38.hex_57.Thm_MixedPB_theorem_1_null_ejr_plus
import Theorems.hex_e2.hex_01.Thm_MixedPB_theorem_2_value_based_ejr_plus
import Theorems.hex_45.hex_45.Thm_MixedPB_min_share_null_eq
import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

namespace MixedPB.Cor2NVLemma
open MixedPB

lemma share_eq {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (pre : Finset P) (B_MES α β : ℝ) (x : ℕ)
    (hB : B_MES = costSet I pre + α * I.budget) :
    AvailableShare I (B_MES + (x : ℝ) * β) pre (IncreasedShare I α β x) := by
  unfold AvailableShare IncreasedShare
  rw [hB]
  field_simp [I.budget_pos.ne']
  ring

end MixedPB.Cor2NVLemma

open MixedPB MixedPB.Cor2NVLemma in
theorem solution :
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P) (B_MES α β αPlus : ℝ) (x : ℕ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R (B_MES + (x : ℝ) * β) pre mesOut →
      IsExAnteIncrease I pre α β x π b → IsNullPayment π →
      IsMinimumVoterBudgetShare I π b αPlus → IsCostMESOutcome I pre b mesOut →
      EJRPlus I αPlus final) ∧
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P)
      (B_MES α β αPlus vstar : ℝ) (x : ℕ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R (B_MES + (x : ℝ) * β) pre mesOut →
      IsExAnteIncrease I pre α β x π b →
      IsValueBasedPayment I I.cost (B_MES + (x : ℝ) * β) pre π vstar →
      IsMinimumVoterBudgetShare I π b αPlus → IncreasedShare I α β x ≤ αPlus →
      IsCostMESOutcome I pre b mesOut →
      EJRPlus I αPlus final) := by
  refine ⟨?_, ?_⟩
  · intro n P _ _ I rules budgets initial final R B_MES α β αPlus x pre mesOut π b
      _ hB hmix hstage hinc hnull hmin hmes
    have hprof : IsPreallocationProfile I pre (IncreasedShare I α β x) π b := hinc
    have hπ : π = fun _ => 0 := funext hnull
    have hT1 := theorem_1_null_ejr_plus I rules budgets initial final R (B_MES + (x : ℝ) * β)
      (IncreasedShare I α β x) pre mesOut π b hmix hstage (share_eq I pre B_MES α β x hB)
      hprof hnull hmes
    have heq : αPlus = IncreasedShare I α β x := by
      subst hπ
      exact min_share_null_eq I _ hprof.1 I.budget_pos b hprof.2.2 αPlus hmin
    rw [heq]; exact hT1
  · intro n P _ _ I rules budgets initial final R B_MES α β αPlus vstar x pre mesOut π b
      _ hB hmix hstage hinc hvb hmin hle hmes
    exact theorem_2_value_based_ejr_plus I rules budgets initial final R (B_MES + (x : ℝ) * β)
      (IncreasedShare I α β x) αPlus vstar pre mesOut π b hmix hstage
      (share_eq I pre B_MES α β x hB) hinc hvb hmin hle hmes

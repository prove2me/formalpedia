-- Prove2me | solution 1 for MixedPB.proposition_3_equal_split_mes_style_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:44:37.383587+00:00
-- url     : https://prove2.me/submissions/dbdd95da-2e85-4737-a948-59275d601a9a

import Theorems.hex_9e.hex_05.Thm_MixedPB_rebalancing_full_equalization
import Theorems.hex_9d.hex_2a.Thm_MixedPB_exists_rebalanced
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

namespace MixedPB.Prop3MSStrict
open MixedPB

/-- Voters 0,1; project 0 (cost 2, both voters), project 1 (cost 1, voter 0); budget 7/2. -/
noncomputable def inst : Instance 2 (Fin 2) where
  budget := 7 / 2
  approvals := ![{0, 1}, {0}]
  cost := ![2, 1]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma sup0 : supporters inst 0 = {0, 1} := by simp only [supporters, inst]; decide
lemma sup1 : supporters inst 1 = {0} := by simp only [supporters, inst]; decide
lemma appr (i : Fin 2) : inst.approvals i = ![{0, 1}, {0}] i := rfl

lemma costP0 : costSet inst {0, 1} = 3 := by
  rw [costSet, Finset.sum_pair (by decide)]; simp [inst]; norm_num

lemma payES0 : equalSplitPayment inst {0, 1} 0 = 2 := by
  unfold equalSplitPayment
  rw [show ({0, 1} : Finset (Fin 2)) ∩ inst.approvals 0 = {0, 1} by simp only [inst]; decide,
    Finset.sum_pair (by decide), sup0, sup1]
  simp [inst]; norm_num

lemma payES1 : equalSplitPayment inst {0, 1} 1 = 1 := by
  unfold equalSplitPayment
  rw [show ({0, 1} : Finset (Fin 2)) ∩ inst.approvals 1 = {0} by simp only [inst]; decide,
    Finset.sum_singleton, sup0]
  simp [inst]

lemma payES : equalSplitPayment inst {0, 1} = ![2, 1] := by
  funext i
  fin_cases i
  · exact payES0
  · exact payES1

/-- The MES-Style run processing project 1, then project 0. -/
noncomputable def s1 : MESStyleState 2 (Fin 2) := ⟨{1}, ![3 / 4, 7 / 4], ![1, 0]⟩
noncomputable def s2 : MESStyleState 2 (Fin 2) := ⟨{0, 1}, ![0, 1 / 2], ![7 / 4, 5 / 4]⟩

lemma step1 : MESStyleStep inst 1 (mesStyleStart (7 / 2)) s1 := by
  refine ⟨by simp [mesStyleStart], by simp [s1, mesStyleStart], Or.inl ⟨?_, 1, ⟨by norm_num, ?_⟩, ?_, ?_⟩⟩
  · rw [sup1]; simp [mesStyleStart, inst]; norm_num
  · rw [sup1]; simp [mesStyleStart, inst]; norm_num
  · rw [sup1]; funext i; fin_cases i <;> simp [s1, mesStyleStart, inst] <;> norm_num
  · rw [sup1]; funext i; fin_cases i <;> simp [s1, mesStyleStart, inst] <;> norm_num

lemma step2 : MESStyleStep inst 0 s1 s2 := by
  refine ⟨by simp [s1], by simp [s1, s2], Or.inl ⟨?_, 5 / 8, ⟨by norm_num, ?_⟩, ?_, ?_⟩⟩
  · rw [sup0, Finset.sum_pair (by decide)]; simp [s1, inst]; norm_num
  · rw [sup0, Finset.sum_pair (by decide)]; simp [s1, inst]; norm_num
  · rw [sup0]; funext i; fin_cases i <;> simp [s1, s2, inst] <;> norm_num
  · rw [sup0]; funext i; fin_cases i <;> simp [s1, s2, inst] <;> norm_num

lemma payMS : IsMESStylePayment inst (7 / 2) {0, 1} ![7 / 4, 5 / 4] :=
  ⟨s2, .step _ _ _ 1 step1 (.step _ _ _ 0 step2 (.refl _)), rfl, rfl⟩

lemma hαB : (1 / 7 : ℝ) * inst.budget = 1 / 2 := by norm_num [inst]

lemma feas (π : Fin 2 → ℝ) (hπ : π = ![2, 1] ∨ π = ![7 / 4, 5 / 4]) :
    PaymentFeasible inst {0, 1} π := by
  refine ⟨?_, ?_⟩
  · rcases hπ with rfl | rfl <;> intro i <;> fin_cases i <;> simp <;> norm_num
  · rw [costP0]; rcases hπ with rfl | rfl <;> simp [Fin.sum_univ_two] <;> norm_num

end MixedPB.Prop3MSStrict

open MixedPB MixedPB.Prop3MSStrict in
theorem solution :
    ∃ (I : Instance 2 (Fin 2)) (P₀ : Finset (Fin 2)) (B_MES α : ℝ)
      (πE πM bE bM : Fin 2 → ℝ) (sE sM : ℝ),
      AvailableShare I B_MES P₀ α ∧ 0 < α ∧ costSet I P₀ ≤ B_MES ∧
      IsEqualSplitPayment I P₀ πE ∧ IsMESStylePayment I B_MES P₀ πM ∧
      IsPreallocationProfile I P₀ α πE bE ∧ IsPreallocationProfile I P₀ α πM bM ∧
      IsMinimumVoterBudgetShare I πE bE sE ∧ IsMinimumVoterBudgetShare I πM bM sM ∧
      sE < sM := by
  have h0 : (0 : ℝ) ≤ 1 / 7 := by norm_num
  obtain ⟨bE, hbE⟩ := exists_rebalanced inst (1 / 7) h0 ![2, 1]
  obtain ⟨bM, hbM⟩ := exists_rebalanced inst (1 / 7) h0 ![7 / 4, 5 / 4]
  have hM := (rebalancing_full_equalization inst (1 / 7) h0 _ bM (by
    rw [hαB]; intro i; fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num) hbM).2
  -- the Equal-Split water level is 3/2
  obtain ⟨⟨hbE0, hbEsum⟩, L, ⟨hLle, j, hj⟩, hLmax⟩ := hbE
  have hbEsum' : bE 0 + bE 1 = 1 / 2 := by
    rw [hαB, Fin.sum_univ_two] at hbEsum; exact hbEsum
  have hLub : L ≤ 3 / 2 := by
    have := hLle 1; simp at this; linarith [hbE0 0]
  have hLlb : 3 / 2 ≤ L := by
    have hprof : BudgetProfile inst (1 / 7) ![0, 1 / 2] := by
      refine ⟨by intro i; fin_cases i <;> simp, ?_⟩
      rw [hαB, Fin.sum_univ_two]; simp
    have hmin : IsMinimumEndowment ![2, 1] ![0, 1 / 2] (3 / 2) := by
      refine ⟨?_, 1, by simp; norm_num⟩
      intro i; fin_cases i <;> simp <;> norm_num
    exact hLmax _ _ hprof hmin
  have hL : L = 3 / 2 := le_antisymm hLub hLlb
  have hE : IsMinimumVoterBudgetShare inst ![2, 1] bE (6 / 7) :=
    ⟨L, ⟨hLle, j, hj⟩, by rw [hL]; norm_num [inst]⟩
  refine ⟨inst, {0, 1}, 7 / 2, 1 / 7, ![2, 1], ![7 / 4, 5 / 4], bE, bM, 6 / 7, _,
    by simp only [AvailableShare, costP0]; norm_num [inst], by norm_num,
    by rw [costP0]; norm_num, payES.symm, payMS,
    ⟨h0, feas _ (Or.inl rfl), ⟨hbE0, hbEsum⟩, L, ⟨hLle, j, hj⟩, hLmax⟩,
    ⟨h0, feas _ (Or.inr rfl), hbM⟩, hE, hM, ?_⟩
  rw [hαB]; simp [Fin.sum_univ_two]; norm_num [inst]

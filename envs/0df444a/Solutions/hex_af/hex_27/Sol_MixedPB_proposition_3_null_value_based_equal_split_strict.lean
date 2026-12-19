-- Prove2me | solution 1 for MixedPB.proposition_3_null_value_based_equal_split_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:41:03.986798+00:00
-- url     : https://prove2.me/submissions/7da1a2bd-13c0-475e-973b-eafb30540b4f

import Theorems.hex_9e.hex_05.Thm_MixedPB_rebalancing_full_equalization
import Theorems.hex_9d.hex_2a.Thm_MixedPB_exists_rebalanced
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

namespace MixedPB.Prop3Strict
open MixedPB

noncomputable def inst : Instance 3 (Fin 2) where
  budget := 10
  approvals := ![{0}, {1}, {1}]
  cost := ![2, 1]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma sup0 : supporters inst 0 = {0} := by simp only [supporters, inst]; decide
lemma sup1 : supporters inst 1 = {1, 2} := by simp only [supporters, inst]; decide

lemma pv0 : projectValue inst inst.cost 0 = 1 := by
  simp only [projectValue, sup0]; simp [inst]
lemma pv1 : projectValue inst inst.cost 1 = 2 := by
  simp only [projectValue, sup1]
  rw [show ({1, 2} : Finset (Fin 3)).card = 2 from rfl]; simp [inst]

lemma uc1 : upperContour inst inst.cost {0} 1 = ∅ := by
  ext q; simp only [upperContour, Finset.mem_filter, Finset.mem_singleton,
    Finset.notMem_empty, iff_false, not_and]
  intro hq; subst hq; rw [pv0, pv1]; norm_num

lemma elig_iff (q : Fin 2) : ThresholdEligible inst inst.cost 8 {0} q ↔ q = 1 := by
  constructor
  · intro h; by_contra hq
    have : q = 0 := by fin_cases q <;> simp_all
    subst this; exact h.1 (by simp)
  · intro hq; subst hq
    refine ⟨by decide, ?_⟩
    rw [uc1]; simp [costSet, inst]

lemma appr (i : Fin 3) : inst.approvals i = ![{0}, {1}, {1}] i := rfl

/-- universal Value-Based payments -/
lemma payVB : valueBasedPayment inst inst.cost {0} 2 = ![1, 0, 0] := by
  funext i
  fin_cases i
  · simp only [valueBasedPayment, appr]
    simp [pv0]; norm_num [inst]
  · simp only [valueBasedPayment, appr]; simp
  · simp only [valueBasedPayment, appr]; simp

lemma payES : equalSplitPayment inst {0} = ![2, 0, 0] := by
  funext i
  fin_cases i
  · simp only [equalSplitPayment, appr]
    simp [sup0]; norm_num [inst]
  · simp only [equalSplitPayment, appr]; simp
  · simp only [equalSplitPayment, appr]; simp

lemma thr : IsThresholdValue inst inst.cost 8 {0} 2 := by
  right
  refine ⟨⟨1, (elig_iff 1).2 rfl, pv1⟩, fun q hq => ?_⟩
  rw [(elig_iff q).1 hq, pv1]

lemma hαB : (3 / 5 : ℝ) * inst.budget = 6 := by norm_num [inst]

lemma rich (π : Fin 3 → ℝ) (hπ : π = ![0, 0, 0] ∨ π = ![1, 0, 0] ∨ π = ![2, 0, 0]) :
    ∀ i, (3 : ℕ) * π i ≤ ∑ j, π j + 3 / 5 * inst.budget := by
  rw [hαB]
  rcases hπ with rfl | rfl | rfl <;> intro i <;> fin_cases i <;>
    simp [Fin.sum_univ_three] <;> norm_num

lemma feas (π : Fin 3 → ℝ) (hπ : π = ![0, 0, 0] ∨ π = ![1, 0, 0] ∨ π = ![2, 0, 0]) :
    PaymentFeasible inst {0} π := by
  have hc : costSet inst {0} = 2 := by simp [costSet, inst]
  refine ⟨?_, ?_⟩
  · rcases hπ with rfl | rfl | rfl <;> intro i <;> fin_cases i <;> simp
  · rw [hc]; rcases hπ with rfl | rfl | rfl <;> simp [Fin.sum_univ_three]

end MixedPB.Prop3Strict

open MixedPB MixedPB.Prop3Strict in
theorem solution :
    ∃ (I : Instance 3 (Fin 2)) (P₀ : Finset (Fin 2)) (B_MES α vstar : ℝ)
      (πN πV πE bN bV bE : Fin 3 → ℝ) (sN sV sE : ℝ),
      AvailableShare I B_MES P₀ α ∧
      IsNullPayment πN ∧ IsValueBasedPayment I I.cost B_MES P₀ πV vstar ∧
      IsEqualSplitPayment I P₀ πE ∧
      IsPreallocationProfile I P₀ α πN bN ∧ IsPreallocationProfile I P₀ α πV bV ∧
      IsPreallocationProfile I P₀ α πE bE ∧
      IsMinimumVoterBudgetShare I πN bN sN ∧ IsMinimumVoterBudgetShare I πV bV sV ∧
      IsMinimumVoterBudgetShare I πE bE sE ∧
      sN = α ∧ sN < sV ∧ sV < sE := by
  have hα : AvailableShare inst 8 {0} (3 / 5) := by
    simp only [AvailableShare, costSet, Finset.sum_singleton]; norm_num [inst]
  have h0 : (0 : ℝ) ≤ 3 / 5 := by norm_num
  obtain ⟨bN, hbN⟩ := exists_rebalanced inst (3 / 5) h0 ![0, 0, 0]
  obtain ⟨bV, hbV⟩ := exists_rebalanced inst (3 / 5) h0 ![1, 0, 0]
  obtain ⟨bE, hbE⟩ := exists_rebalanced inst (3 / 5) h0 ![2, 0, 0]
  have hN := (rebalancing_full_equalization inst (3 / 5) h0 _ bN (rich _ (Or.inl rfl)) hbN).2
  have hV := (rebalancing_full_equalization inst (3 / 5) h0 _ bV
    (rich _ (Or.inr (Or.inl rfl))) hbV).2
  have hE := (rebalancing_full_equalization inst (3 / 5) h0 _ bE
    (rich _ (Or.inr (Or.inr rfl))) hbE).2
  refine ⟨inst, {0}, 8, 3 / 5, 2, ![0, 0, 0], ![1, 0, 0], ![2, 0, 0], bN, bV, bE, _, _, _,
    hα, ?_, ⟨inst.cost_pos, thr, payVB.symm⟩, payES.symm,
    ⟨h0, feas _ (Or.inl rfl), hbN⟩, ⟨h0, feas _ (Or.inr (Or.inl rfl)), hbV⟩,
    ⟨h0, feas _ (Or.inr (Or.inr rfl)), hbE⟩, hN, hV, hE, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> rfl
  · rw [hαB]; simp [Fin.sum_univ_three]; norm_num [inst]
  · rw [hαB]; simp [Fin.sum_univ_three]; norm_num [inst]
  · rw [hαB]; simp [Fin.sum_univ_three]; norm_num [inst]

-- Prove2me | solution 1 for MixedPB.ex_ante_increase_can_lower_value_based_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:40:47.934888+00:00
-- url     : https://prove2.me/submissions/2ba8d7f9-dc52-4300-a6e5-7d65cace5bfe

import Theorems.hex_9e.hex_05.Thm_MixedPB_rebalancing_full_equalization
import Theorems.hex_9d.hex_2a.Thm_MixedPB_exists_rebalanced
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

namespace MixedPB.ExAnteDrop
open MixedPB

noncomputable def inst : Instance 3 (Fin 2) where
  budget := 40
  approvals := ![{0, 1}, {1}, {1}]
  cost := ![10, 31]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; fin_cases p <;> simp
  support_nonempty := by intro p; fin_cases p <;> decide

lemma sup0 : supporters inst 0 = {0} := by simp only [supporters, inst]; decide
lemma sup1 : supporters inst 1 = {0, 1, 2} := by simp only [supporters, inst]; decide

lemma pv0 : projectValue inst inst.cost 0 = 1 := by
  simp only [projectValue, sup0]; simp [inst]
lemma pv1 : projectValue inst inst.cost 1 = 3 := by
  simp only [projectValue, sup1]
  rw [show ({0, 1, 2} : Finset (Fin 3)).card = 3 from rfl]; simp [inst]

lemma uc1 : upperContour inst inst.cost {0} 1 = ∅ := by
  ext q; simp only [upperContour, Finset.mem_filter, Finset.mem_singleton,
    Finset.notMem_empty, iff_false, not_and]
  intro hq; subst hq; rw [pv0, pv1]; norm_num

lemma elig_iff (B : ℝ) (q : Fin 2) :
    ThresholdEligible inst inst.cost B {0} q ↔ q = 1 ∧ 31 ≤ B := by
  constructor
  · intro h
    have hq : q = 1 := by
      by_contra hq
      have : q = 0 := by fin_cases q <;> simp_all
      subst this; exact h.1 (by simp)
    subst hq
    refine ⟨rfl, ?_⟩
    have := h.2; rw [uc1] at this; simpa [costSet, inst] using this
  · rintro ⟨rfl, hB⟩
    refine ⟨by decide, ?_⟩
    rw [uc1]; simpa [costSet, inst] using hB

lemma appr (i : Fin 3) : inst.approvals i = ![{0, 1}, {1}, {1}] i := rfl

lemma inter0 : ({0} : Finset (Fin 2)) ∩ {0, 1} = {0} := by decide
lemma inter1 : ({0} : Finset (Fin 2)) ∩ {1} = ∅ := by decide

lemma pay (t : ℝ) (_ht : 0 ≤ t) :
    valueBasedPayment inst inst.cost {0} t = ![10 / max 1 t, 0, 0] := by
  funext i
  fin_cases i
  · simp only [valueBasedPayment, appr]
    show ∑ p ∈ ({0} : Finset (Fin 2)) ∩ {0, 1},
      inst.cost p / max (projectValue inst inst.cost p) t = 10 / max 1 t
    rw [inter0, Finset.sum_singleton, pv0]
    simp [inst]
  · simp only [valueBasedPayment, appr]; simp
  · simp only [valueBasedPayment, appr]; simp

end MixedPB.ExAnteDrop

open MixedPB MixedPB.ExAnteDrop in
theorem solution :
    ∃ (I : Instance 3 (Fin 2)) (pre : Finset (Fin 2)) (B_MES β α α' v v' : ℝ)
      (b b' : Fin 3 → ℝ) (s s' : ℝ),
      0 < β ∧ 0 ≤ α ∧
      AvailableShare I B_MES pre α ∧ AvailableShare I (B_MES + β) pre α' ∧
      IsThresholdValue I I.cost B_MES pre v ∧
      IsThresholdValue I I.cost (B_MES + β) pre v' ∧
      IsRebalanced I α (valueBasedPayment I I.cost pre v) b ∧
      IsMinimumVoterBudgetShare I (valueBasedPayment I I.cost pre v) b s ∧
      IsRebalanced I α' (valueBasedPayment I I.cost pre v') b' ∧
      IsMinimumVoterBudgetShare I (valueBasedPayment I I.cost pre v') b' s' ∧
      s' < s := by
  have hα : AvailableShare inst 30 {0} (1 / 2) := by
    simp only [AvailableShare, costSet, Finset.sum_singleton]; norm_num [inst]
  have hα' : AvailableShare inst (30 + 1) {0} (21 / 40) := by
    simp only [AvailableShare, costSet, Finset.sum_singleton]; norm_num [inst]
  have hαB : (1 / 2 : ℝ) * inst.budget = 20 := by norm_num [inst]
  have hαB' : (21 / 40 : ℝ) * inst.budget = 21 := by norm_num [inst]
  have hp0 : valueBasedPayment inst inst.cost {0} 0 = ![10, 0, 0] := by
    rw [pay 0 le_rfl]; norm_num
  have hp3 : valueBasedPayment inst inst.cost {0} 3 = ![10 / 3, 0, 0] := by
    rw [pay 3 (by norm_num)]; norm_num
  obtain ⟨b, hb⟩ := exists_rebalanced inst (1 / 2) (by norm_num) ![10, 0, 0]
  obtain ⟨b', hb'⟩ := exists_rebalanced inst (21 / 40) (by norm_num) ![10 / 3, 0, 0]
  have hS := (rebalancing_full_equalization inst (1 / 2) (by norm_num) _ b
    (by rw [hαB]; intro i; fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num) hb).2
  have hS' := (rebalancing_full_equalization inst (21 / 40) (by norm_num) _ b'
    (by rw [hαB']; intro i; fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num) hb').2
  refine ⟨inst, {0}, 30, 1, 1 / 2, 21 / 40, 0, 3, b, b', _, _, by norm_num, by norm_num,
    hα, hα', ?_, ?_, by rw [hp0]; exact hb, by rw [hp0]; exact hS,
    by rw [hp3]; exact hb', by rw [hp3]; exact hS', ?_⟩
  · left
    refine ⟨fun ⟨p, hp⟩ => ?_, rfl⟩
    have := ((elig_iff 30 p).1 hp).2; norm_num at this
  · right
    refine ⟨⟨1, (elig_iff _ 1).2 ⟨rfl, by norm_num⟩, pv1⟩, fun q hq => ?_⟩
    rw [((elig_iff _ q).1 hq).1, pv1]
  · rw [hαB, hαB']
    simp [Fin.sum_univ_three]
    norm_num [inst]

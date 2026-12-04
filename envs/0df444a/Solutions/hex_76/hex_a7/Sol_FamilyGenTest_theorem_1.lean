-- Prove2me | solution 1 for FamilyGenTest.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:36:47.914483+00:00
-- url     : https://prove2.me/submissions/439fff2e-64b0-4e11-ace5-15139107d99f

import Mathlib
import Definitions.hex_fb.hex_44.Def_FamilyGenTest_Pmax
import Theorems.hex_40.hex_ea.Thm_FamilyGenTest_eq_4
import Theorems.hex_c6.hex_43.Thm_FamilyGenTest_ec_3_iff_ec_6
import Theorems.hex_07.hex_e1.Thm_FamilyGenTest_threshold_equivalence

namespace FamilyGenTest.Theorem1

open FamilyGenTest

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma risk_mem (μ : Prior I) (s : State I) (hs : Feasible μ s) (i : I) :
    0 ≤ risk μ s i ∧ risk μ s i ≤ 1 := by
  have hnn : ∀ γ, 0 ≤ marginal μ s i γ := fun γ => by
    unfold marginal posterior
    refine Finset.sum_nonneg fun g _ => ?_
    split_ifs
    · exact div_nonneg (μ.nonneg g) (Finset.sum_nonneg fun g _ => μ.nonneg g)
    · exact le_rfl
  have hsum : ∑ γ, marginal μ s i γ = 1 := by
    have h1 : ∀ γ, marginal μ s i γ = ∑ g, if g i = γ then posterior μ s g else 0 := by
      intro γ
      unfold marginal
      rw [← Finset.sum_filter]
      apply Finset.sum_subset
      · intro g hg; simp only [Finset.mem_filter] at hg ⊢; exact ⟨Finset.mem_univ _, hg.2⟩
      · intro g hg hg'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg hg'
        have : g ∉ compatible s := fun h => hg' ⟨h, hg⟩
        simp [posterior, this]
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    unfold posterior
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
    exact div_self (ne_of_gt hs)
  rw [Fin.sum_univ_three] at hsum
  unfold risk
  have := hnn 0; have := hnn 1; have := hnn 2
  constructor <;> linarith

end FamilyGenTest.Theorem1

open FamilyGenTest FamilyGenTest.Theorem1 in
theorem solution {I : Type*} [Fintype I] [DecidableEq I] (R : Rewards I) (μ : Prior I)
    (hR : CensoredOrder R) (s : State I) (hs : Feasible μ s) :
    (∀ i, s i = none → ThresholdsExist R μ s i → Pmin R μ s i ≤ Pmax R μ s i) ∧
    (∀ i, s i = none → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (0 ≤ gap R μ s i p ↔
        ThresholdsExist R μ s i ∧ Pmin R μ s i ≤ p ∧ p ≤ Pmax R μ s i)) ∧
    (∀ i, s i = none →
      Qstar R μ s i - stopValue R μ s = gap R μ s i (risk μ s i) ∧
      (stopValue R μ s ≤ Qstar R μ s i ↔ RiskBetween R μ s i)) ∧
    ((∃ i, s i = none ∧ RiskBetween R μ s i) →
      ∃ π : Policy I, IsOptimal R μ π ∧ π.1 s ≠ none) ∧
    ((¬ ∃ i, s i = none ∧ RiskBetween R μ s i) →
      (∃ π : Policy I, IsOptimal R μ π ∧ π.1 s = none) ∧
      ∀ π : Policy I, IsOptimal R μ π → π.1 s = none) := by
  have hT := fun i => (threshold_equivalence (I := I)).2 R μ s i hR
  have hc : ∀ i, s i = none →
      Qstar R μ s i - stopValue R μ s = gap R μ s i (risk μ s i) ∧
      (stopValue R μ s ≤ Qstar R μ s i ↔ RiskBetween R μ s i) := by
    intro i hi
    have hq := (ec_3_iff_ec_6 R μ s hs i hi).1
    have hr := risk_mem μ s hs i
    refine ⟨hq, ?_⟩
    rw [RiskBetween, ← (hT i).2 _ hr.1 hr.2, ← hq, sub_nonneg]
  obtain ⟨_, ⟨π0, hπ0⟩, hiff⟩ := eq_4 R μ
  have hg0 := (hiff π0).1 hπ0
  refine ⟨fun i _ => (hT i).1, fun i _ => (hT i).2, hc, ?_, ?_⟩
  · rintro ⟨i, hi, hb⟩
    have hle := ((hc i hi).2).2 hb
    have hiA : some i ∈ actionSet s := by
      unfold actionSet; simp [untested, hi]
    by_cases h0 : π0.1 s ≠ none
    · exact ⟨π0, hπ0, h0⟩
    rw [not_not] at h0
    classical
    let π : Policy I := ⟨fun t => if t = s then some i else π0.1 t, fun t => by
      by_cases h : t = s
      · subst h; simpa using hiA
      · simpa [h] using π0.2 t⟩
    refine ⟨π, (hiff π).2 fun t ht a ha => ?_, by simp [π]⟩
    by_cases h : t = s
    · subst h
      have := hg0 t ht a ha
      rw [h0] at this
      simp only [π, if_true]
      exact this.trans hle
    · simpa [π, h] using hg0 t ht a ha
  · intro hno
    have hall : ∀ π : Policy I, IsOptimal R μ π → π.1 s = none := by
      intro π hπ
      rcases hp : π.1 s with _ | j
      · rfl
      · exfalso
        have hj : j ∈ untested s := by
          have := π.2 s; rw [hp] at this
          unfold actionSet at this; simpa using this
        have hjn : s j = none := by simpa [untested] using hj
        have hge := (hiff π).1 hπ s hs none (Finset.mem_insert_self _ _)
        rw [hp] at hge
        exact hno ⟨j, hjn, ((hc j hjn).2).1 hge⟩
    exact ⟨⟨π0, hπ0, hall π0 hπ0⟩, hall⟩

-- Prove2me | solution 1 for ConsumerMenuComplexity.Independent.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:00:02.346264+00:00
-- url     : https://prove2.me/submissions/9f5bd43f-43d5-494f-9818-b73b251e4dd3

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped NNReal ENNReal

namespace ConsumerMenuComplexity.Independent
namespace TgtAux55
open Basics

lemma ou_option (a b p : ℝ) (v : TypeSpace) :
    optionUtility (option a b p) v = a * (v 0 : ℝ) + b * (v 1 : ℝ) - p := by
  simp [optionUtility_eq, option]

lemma targetUtility_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ targetUtility x := by
  unfold targetUtility; split_ifs with h
  · positivity
  · push Not at h; linarith

lemma tangent_le {t x : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) (hx : 0 ≤ x) :
    (1 + t) / 4 * x - t ^ 2 / 8 ≤ targetUtility x := by
  unfold targetUtility; split_ifs with h
  · nlinarith [sq_nonneg (x - t)]
  · push Not at h
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 - t) (by linarith : (0:ℝ) ≤ 2 * x - t - 2)]

lemma tangent_eq {x : ℝ} (hx2 : x ≤ 2) :
    (1 + x) / 4 * x - x ^ 2 / 8 = targetUtility x := by
  unfold targetUtility; rw [if_pos hx2]; ring

lemma one_le {x : ℝ} : x - 1 ≤ targetUtility x := by
  unfold targetUtility; split_ifs with h
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 - x) (by linarith : (0:ℝ) ≤ 4 - x)]
  · linarith

lemma one_eq {x : ℝ} (h : ¬ x ≤ 2) : x - 1 = targetUtility x := by
  unfold targetUtility; rw [if_neg h]


lemma selected_eq1 (v : TypeSpace) : selected targetItemOneMechanism v =
    if (v 0 : ℝ) ≤ 2 then tangentOption (v 0) else option 1 0 1 := by
  by_cases h : (v 0 : ℝ) ≤ 2
  · rw [if_pos h]; simp only [selected, targetItemOneMechanism, if_pos h]
  · rw [if_neg h]; simp only [selected, targetItemOneMechanism, if_neg h]; rfl

lemma measurable_targetUtility : Measurable targetUtility := by
  unfold targetUtility
  exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)

end TgtAux55
end ConsumerMenuComplexity.Independent

open ConsumerMenuComplexity.Independent ConsumerMenuComplexity.Independent.Basics
  ConsumerMenuComplexity.Independent.TgtAux55

theorem solution :
    ValidMenu targetItemOneMenu ∧ Admissible targetItemOneMechanism ∧
    Selects targetItemOneMenu targetItemOneMechanism ∧
    (∀ o ∈ targetItemOneMenu, o.1 1 = 0) ∧
    (∀ v : TypeSpace, utility targetItemOneMechanism v = targetUtility (v 0)) := by
  have hV : ValidMenu targetItemOneMenu := by
    refine ⟨Or.inr (Or.inr rfl), ?_⟩
    rintro o (⟨t, ht0, ht2, rfl⟩ | rfl | rfl)
    · refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i
        · simp [tangentOption, option]; constructor <;> linarith
        · simp [tangentOption, option]
      · simp [tangentOption, option]; linarith
      · simp [tangentOption, option]; positivity
    · refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i <;> simp [option]
      · simp [option]
      · simp [option]
    · refine ⟨fun i => ?_, ?_, ?_⟩
      · fin_cases i <;> simp [nullOption, option]
      · simp [nullOption, option]
      · simp [nullOption, option]
  have hU : ∀ v : TypeSpace, utility targetItemOneMechanism v = targetUtility (v 0) := by
    intro v
    rw [utility_eq_optionUtility, selected_eq1]
    split_ifs with h2
    · rw [tangentOption, ou_option, ← tangent_eq h2]; ring
    · rw [ou_option, ← one_eq h2]; ring
  have hSel : Selects targetItemOneMenu targetItemOneMechanism := by
    intro v
    have hx : (0:ℝ) ≤ v 0 := (v 0).2
    refine ⟨?_, ?_⟩
    · rw [selected_eq1]
      split_ifs with h2
      · exact Or.inl ⟨v 0, hx, h2, rfl⟩
      · exact Or.inr (Or.inl rfl)
    · rw [hU]
      rintro o (⟨t, ht0, ht2, rfl⟩ | rfl | rfl)
      · rw [tangentOption, ou_option]
        have := tangent_le ht0 ht2 hx
        linarith
      · rw [ou_option]; linarith [one_le (x := (v 0 : ℝ))]
      · rw [nullOption, ou_option]; linarith [targetUtility_nonneg hx]
  have hs2 : MeasurableSet {v : TypeSpace | (v 0 : ℝ) ≤ 2} := by
    apply measurableSet_le <;> fun_prop
  have hq : Measurable targetItemOneMechanism.q := by
    unfold targetItemOneMechanism
    refine Measurable.ite hs2 ?_ measurable_const
    unfold tangentOption option
    apply measurable_pi_lambda
    intro i; fin_cases i
    · simp; fun_prop
    · simp
  have hs : Measurable targetItemOneMechanism.s := by
    unfold targetItemOneMechanism
    refine Measurable.ite hs2 ?_ measurable_const
    unfold tangentOption option
    simp only
    fun_prop
  refine ⟨hV, admissible_of_selects hV hSel hq hs, hSel, ?_, hU⟩
  rintro o (⟨t, ht0, ht2, rfl⟩ | rfl | rfl)
  · simp [tangentOption, option]
  · simp [option]
  · simp [nullOption, option]

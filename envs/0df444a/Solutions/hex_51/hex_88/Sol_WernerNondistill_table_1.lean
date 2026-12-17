-- Prove2me | solution 1 for WernerNondistill.table_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:44:46.329621+00:00
-- url     : https://prove2.me/submissions/fa174cc6-067c-4419-a8c7-10d45a552bfd

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma
import Theorems.hex_e3.hex_f9.Thm_WernerNondistill_gamma_well_defined

open Matrix
open WernerNondistill

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private lemma cont_pPoly (k : ℕ) : Continuous (pPoly k) := by
  unfold pPoly
  by_cases h : Odd k
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false]
    by_cases h2 : Odd (k / 2)
    · simp only [h2, if_true]; fun_prop
    · simp only [h2, if_false]; fun_prop

private lemma cont_rPoly (k : ℕ) : Continuous (rPoly k) := by
  unfold rPoly; fun_prop

private lemma gamma_eq_of (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha : a ∈ Set.Ioc 0 (1 / 2))
    (hp : pPoly k a = 0) : gamma k = a := by
  obtain ⟨⟨x, -, huniq⟩, hg, hpg⟩ := gamma_well_defined k hk
  exact (huniq (gamma k) ⟨hg, hpg⟩).trans (huniq a ⟨ha, hp⟩).symm

private lemma rPoly_strictAnti (k : ℕ) (hk : 1 ≤ k) : StrictAntiOn (rPoly k) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  simp only [rPoly]
  have h1 : (1 + x) ^ k < (1 + y) ^ k :=
    pow_lt_pow_left₀ (by linarith) (by linarith [hx.1]) (by omega)
  have h2 : (1 - y) ^ k ≤ (1 - x) ^ k := pow_le_pow_left₀ (by linarith [hy.2]) (by linarith) k
  linarith

private lemma eta_eq_of (k : ℕ) (hk : 1 ≤ k) (a : ℝ) (ha : a ∈ Set.Ioc 0 1)
    (hr : rPoly k a = 0) : eta k = a := by
  have hS : {b : ℝ | b ∈ Set.Ioc 0 1 ∧ rPoly k b = 0} = {a} := by
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hb, hrb⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := rPoly_strictAnti k hk ⟨hb.1.le, hb.2⟩ ⟨ha.1.le, ha.2⟩ h; linarith
      · have := rPoly_strictAnti k hk ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ h; linarith
    · rintro rfl; exact ⟨ha, hr⟩
  unfold eta; rw [hS, csSup_singleton]

private lemma pP3 (a : ℝ) : pPoly 3 a = 1 - 2 * (3 * a ^ 1) := by
  have h : Odd 3 := by decide
  simp only [pPoly, h, if_true, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  try ring

private lemma pP4 (a : ℝ) : pPoly 4 a = 1 + 2 * a ^ 4 - 4 * (2 * a ^ 1 + a ^ 3) := by
  have h : ¬ Odd 4 := by decide
  have hf : (Finset.Ico 1 (4 / 2)).filter Odd = {1} := by decide
  have h4 : ¬ Odd (4 / 2) := by decide
  simp only [pPoly, h, if_false, hf, h4, if_true]
  simp [Finset.sum_insert, Nat.choose]
  try ring

private lemma pP5 (a : ℝ) : pPoly 5 a = 1 - 2 * (5 * a ^ 1 + 10 * a ^ 3) := by
  have h : Odd 5 := by decide
  simp only [pPoly, h, if_true, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  try ring

private lemma pP6 (a : ℝ) : pPoly 6 a = 1 + 2 * a ^ 6 - 6 * (2 * a ^ 1 + a ^ 5) - 3 / 2 * 20 * a ^ 3 := by
  have h : ¬ Odd 6 := by decide
  have hf : (Finset.Ico 1 (6 / 2)).filter Odd = {1} := by decide
  have h4 : Odd (6 / 2) := by decide
  simp only [pPoly, h, if_false, hf, h4, if_true]
  simp [Finset.sum_insert, Nat.choose]
  try ring

private lemma pP7 (a : ℝ) : pPoly 7 a = 1 - 2 * (7 * a ^ 1 + 35 * a ^ 3 + 21 * a ^ 5) := by
  have h : Odd 7 := by decide
  simp only [pPoly, h, if_true, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  try ring

private lemma pP8 (a : ℝ) : pPoly 8 a = 1 + 2 * a ^ 8 - 8 * (2 * a ^ 1 + a ^ 7) - 56 * (2 * a ^ 3 + a ^ 5) := by
  have h : ¬ Odd 8 := by decide
  have hf : (Finset.Ico 1 (8 / 2)).filter Odd = {1, 3} := by decide
  have h4 : ¬ Odd (8 / 2) := by decide
  simp only [pPoly, h, if_false, hf, h4, if_true]
  simp [Finset.sum_insert, Nat.choose]
  try ring

private lemma pP9 (a : ℝ) : pPoly 9 a = 1 - 2 * (9 * a ^ 1 + 84 * a ^ 3 + 126 * a ^ 5 + 36 * a ^ 7) := by
  have h : Odd 9 := by decide
  simp only [pPoly, h, if_true, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  try ring

private lemma e2 : |eta 2 - 0.250000000000| ≤ 5 / 10 ^ 13 := by
  have he := eta_eq_of 2 (by norm_num) (1 / 4) ⟨by norm_num, by norm_num⟩ (by simp [rPoly]; norm_num)
  rw [he]; norm_num

private lemma g2 : |gamma 2 - 0.500000000000| ≤ 5 / 10 ^ 13 := by
  have hp : pPoly 2 (1 / 2) = 0 := by
    have h : ¬ Odd 2 := by decide
    have hf : (Finset.Ico 1 (2 / 2)).filter Odd = ∅ := by decide
    have h4 : Odd (2 / 2) := by decide
    simp only [pPoly, h, if_false, hf, h4, if_true]
    norm_num
  have hg := gamma_eq_of 2 (le_refl _) (1 / 2) ⟨by norm_num, by norm_num⟩ hp
  rw [hg]; norm_num

private lemma e3 : |eta 3 - 0.165164800491| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.165164800491 : ℝ) - 5 / 10 ^ 13) (0.165164800491 + 5 / 10 ^ 13),
      rPoly 3 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (rPoly 3 (0.165164800491 + 5 / 10 ^ 13)) (rPoly 3 (0.165164800491 - 5 / 10 ^ 13)) := by
      simp only [rPoly]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_rPoly 3).continuousOn h0
  have he := eta_eq_of 3 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [he, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma g3 : |gamma 3 - 0.166666666667| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.166666666667 : ℝ) - 5 / 10 ^ 13) (0.166666666667 + 5 / 10 ^ 13),
      pPoly 3 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (pPoly 3 (0.166666666667 + 5 / 10 ^ 13)) (pPoly 3 (0.166666666667 - 5 / 10 ^ 13)) := by
      rw [pP3, pP3]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_pPoly 3).continuousOn h0
  have hg := gamma_eq_of 3 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [hg, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma e4 : |eta 4 - 0.123133086084| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.123133086084 : ℝ) - 5 / 10 ^ 13) (0.123133086084 + 5 / 10 ^ 13),
      rPoly 4 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (rPoly 4 (0.123133086084 + 5 / 10 ^ 13)) (rPoly 4 (0.123133086084 - 5 / 10 ^ 13)) := by
      simp only [rPoly]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_rPoly 4).continuousOn h0
  have he := eta_eq_of 4 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [he, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma g4 : |gamma 4 - 0.124103599697| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.124103599697 : ℝ) - 5 / 10 ^ 13) (0.124103599697 + 5 / 10 ^ 13),
      pPoly 4 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (pPoly 4 (0.124103599697 + 5 / 10 ^ 13)) (pPoly 4 (0.124103599697 - 5 / 10 ^ 13)) := by
      rw [pP4, pP4]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_pPoly 4).continuousOn h0
  have hg := gamma_eq_of 4 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [hg, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma e5 : |eta 5 - 0.098109482185| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.098109482185 : ℝ) - 5 / 10 ^ 13) (0.098109482185 + 5 / 10 ^ 13),
      rPoly 5 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (rPoly 5 (0.098109482185 + 5 / 10 ^ 13)) (rPoly 5 (0.098109482185 - 5 / 10 ^ 13)) := by
      simp only [rPoly]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_rPoly 5).continuousOn h0
  have he := eta_eq_of 5 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [he, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma g5 : |gamma 5 - 0.098111200886| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.098111200886 : ℝ) - 5 / 10 ^ 13) (0.098111200886 + 5 / 10 ^ 13),
      pPoly 5 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (pPoly 5 (0.098111200886 + 5 / 10 ^ 13)) (pPoly 5 (0.098111200886 - 5 / 10 ^ 13)) := by
      rw [pP5, pP5]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_pPoly 5).continuousOn h0
  have hg := gamma_eq_of 5 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [hg, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma e6 : |eta 6 - 0.081523681041| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.081523681041 : ℝ) - 5 / 10 ^ 13) (0.081523681041 + 5 / 10 ^ 13),
      rPoly 6 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (rPoly 6 (0.081523681041 + 5 / 10 ^ 13)) (rPoly 6 (0.081523681041 - 5 / 10 ^ 13)) := by
      simp only [rPoly]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_rPoly 6).continuousOn h0
  have he := eta_eq_of 6 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [he, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma g6 : |gamma 6 - 0.081955364899| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.081955364899 : ℝ) - 5 / 10 ^ 13) (0.081955364899 + 5 / 10 ^ 13),
      pPoly 6 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (pPoly 6 (0.081955364899 + 5 / 10 ^ 13)) (pPoly 6 (0.081955364899 - 5 / 10 ^ 13)) := by
      rw [pP6, pP6]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_pPoly 6).continuousOn h0
  have hg := gamma_eq_of 6 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [hg, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma e7 : |eta 7 - 0.069728502945| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.069728502945 : ℝ) - 5 / 10 ^ 13) (0.069728502945 + 5 / 10 ^ 13),
      rPoly 7 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (rPoly 7 (0.069728502945 + 5 / 10 ^ 13)) (rPoly 7 (0.069728502945 - 5 / 10 ^ 13)) := by
      simp only [rPoly]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_rPoly 7).continuousOn h0
  have he := eta_eq_of 7 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [he, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma g7 : |gamma 7 - 0.069728504012| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.069728504012 : ℝ) - 5 / 10 ^ 13) (0.069728504012 + 5 / 10 ^ 13),
      pPoly 7 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (pPoly 7 (0.069728504012 + 5 / 10 ^ 13)) (pPoly 7 (0.069728504012 - 5 / 10 ^ 13)) := by
      rw [pP7, pP7]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_pPoly 7).continuousOn h0
  have hg := gamma_eq_of 7 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [hg, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma e8 : |eta 8 - 0.060912117517| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.060912117517 : ℝ) - 5 / 10 ^ 13) (0.060912117517 + 5 / 10 ^ 13),
      rPoly 8 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (rPoly 8 (0.060912117517 + 5 / 10 ^ 13)) (rPoly 8 (0.060912117517 - 5 / 10 ^ 13)) := by
      simp only [rPoly]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_rPoly 8).continuousOn h0
  have he := eta_eq_of 8 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [he, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma g8 : |gamma 8 - 0.060914841075| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.060914841075 : ℝ) - 5 / 10 ^ 13) (0.060914841075 + 5 / 10 ^ 13),
      pPoly 8 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (pPoly 8 (0.060914841075 + 5 / 10 ^ 13)) (pPoly 8 (0.060914841075 - 5 / 10 ^ 13)) := by
      rw [pP8, pP8]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_pPoly 8).continuousOn h0
  have hg := gamma_eq_of 8 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [hg, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma e9 : |eta 9 - 0.054073411933| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.054073411933 : ℝ) - 5 / 10 ^ 13) (0.054073411933 + 5 / 10 ^ 13),
      rPoly 9 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (rPoly 9 (0.054073411933 + 5 / 10 ^ 13)) (rPoly 9 (0.054073411933 - 5 / 10 ^ 13)) := by
      simp only [rPoly]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_rPoly 9).continuousOn h0
  have he := eta_eq_of 9 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [he, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

private lemma g9 : |gamma 9 - 0.054073411934| ≤ 5 / 10 ^ 13 := by
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc ((0.054073411934 : ℝ) - 5 / 10 ^ 13) (0.054073411934 + 5 / 10 ^ 13),
      pPoly 9 a = 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (pPoly 9 (0.054073411934 + 5 / 10 ^ 13)) (pPoly 9 (0.054073411934 - 5 / 10 ^ 13)) := by
      rw [pP9, pP9]
      constructor <;> norm_num
    exact intermediate_value_Icc' (by norm_num) (cont_pPoly 9).continuousOn h0
  have hg := gamma_eq_of 9 (by norm_num) a ⟨by linarith [ha.1], by linarith [ha.2]⟩ hfa
  rw [hg, abs_sub_le_iff]
  constructor <;> linarith [ha.1, ha.2]

/-- **Table 1.** The sixteen printed values of `η_k` and `γ_k`, `k = 2, …, 9`, each within
`5·10⁻¹³` (rounded to twelve decimals). -/
theorem solution :
      |eta 2 - 0.250000000000| ≤ 5 / 10 ^ 13 ∧ |gamma 2 - 0.500000000000| ≤ 5 / 10 ^ 13 ∧
      |eta 3 - 0.165164800491| ≤ 5 / 10 ^ 13 ∧ |gamma 3 - 0.166666666667| ≤ 5 / 10 ^ 13 ∧
      |eta 4 - 0.123133086084| ≤ 5 / 10 ^ 13 ∧ |gamma 4 - 0.124103599697| ≤ 5 / 10 ^ 13 ∧
      |eta 5 - 0.098109482185| ≤ 5 / 10 ^ 13 ∧ |gamma 5 - 0.098111200886| ≤ 5 / 10 ^ 13 ∧
      |eta 6 - 0.081523681041| ≤ 5 / 10 ^ 13 ∧ |gamma 6 - 0.081955364899| ≤ 5 / 10 ^ 13 ∧
      |eta 7 - 0.069728502945| ≤ 5 / 10 ^ 13 ∧ |gamma 7 - 0.069728504012| ≤ 5 / 10 ^ 13 ∧
      |eta 8 - 0.060912117517| ≤ 5 / 10 ^ 13 ∧ |gamma 8 - 0.060914841075| ≤ 5 / 10 ^ 13 ∧
      |eta 9 - 0.054073411933| ≤ 5 / 10 ^ 13 ∧ |gamma 9 - 0.054073411934| ≤ 5 / 10 ^ 13 :=
  ⟨e2, g2, e3, g3, e4, g4, e5, g5, e6, g6, e7, g7, e8, g8, e9, g9⟩

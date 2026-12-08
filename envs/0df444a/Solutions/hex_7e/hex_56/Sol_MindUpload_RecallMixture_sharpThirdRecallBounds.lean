-- Prove2me | solution 1 for MindUpload.RecallMixture.sharpThirdRecallBounds
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T22:25:40.510617+00:00
-- url     : https://prove2.me/submissions/a9abba9d-d3e1-4c83-ae46-e23a72e8f876

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
open scoped BigOperators

theorem solution (a b : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hab : a ^ 2 ≤ b) (hb : b ≤ a) :
    (∀ (n : ℕ) (w x : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      (∑ i, w i) = 1 → (∑ i, w i * x i) = a → (∑ i, w i * x i ^ 2) = b →
      b ^ 2 / a ≤ (∑ i, w i * x i ^ 3) ∧
      (∑ i, w i * x i ^ 3) ≤ b - (a - b) ^ 2 / (1 - a)) ∧
    (∀ c ∈ ({b ^ 2 / a, b - (a - b) ^ 2 / (1 - a)} : Set ℝ),
      ∃ w x : Fin 2 → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
        (∑ i, w i) = 1 ∧ (∑ i, w i * x i) = a ∧ (∑ i, w i * x i ^ 2) = b ∧
        (∑ i, w i * x i ^ 3) = c) := by
  have h1a : (0 : ℝ) < 1 - a := by linarith
  have h1ane : (1 - a) ≠ 0 := ne_of_gt h1a
  have hane : a ≠ 0 := ne_of_gt ha
  have hbpos : 0 < b := lt_of_lt_of_le (pow_pos ha 2) hab
  have hbne : b ≠ 0 := ne_of_gt hbpos
  have hD : (0 : ℝ) < 1 - 2 * a + b := by
    have hsq : (0 : ℝ) < (1 - a) ^ 2 := pow_pos h1a 2
    nlinarith [hab, hsq]
  have hDne : (1 - 2 * a + b) ≠ 0 := ne_of_gt hD
  set s := (a - b) / (1 - a) with hs_def
  have hs_nonneg : 0 ≤ s := div_nonneg (by linarith) h1a.le
  have hs_le_one : s ≤ 1 := by
    rw [hs_def, div_le_one h1a]
    nlinarith [hab, sq_nonneg (a - 1)]
  constructor
  · intro n w x hw hx hw1 hm1 hm2
    -- Lower bound: double-sum identity
    have hnn : 0 ≤ ∑ i, ∑ j, w i * w j * (x i * x j * (x i - x j) ^ 2) := by
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (mul_nonneg (hw i) (hw j))
        (mul_nonneg (mul_nonneg (hx i).1 (hx j).1) (sq_nonneg _))
    have h_eq : (∑ i, ∑ j, w i * w j * (x i * x j * (x i - x j) ^ 2))
        = 2 * ((∑ i, w i * x i) * (∑ i, w i * x i ^ 3) - (∑ i, w i * x i ^ 2) ^ 2) := by
      have hexp : ∀ i j : Fin n, w i * w j * (x i * x j * (x i - x j) ^ 2)
          = (w i * x i ^ 3) * (w j * x j) + (w i * x i) * (w j * x j ^ 3)
            - (w i * x i ^ 2) * (w j * x j ^ 2) - (w i * x i ^ 2) * (w j * x j ^ 2) := by
        intro i j; ring
      simp_rw [hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
      ring
    rw [h_eq, hm1, hm2] at hnn
    have hlower : b ^ 2 ≤ a * (∑ i, w i * x i ^ 3) := by linarith
    have hlo : b ^ 2 / a ≤ ∑ i, w i * x i ^ 3 := by
      rw [div_le_iff₀ ha, mul_comm]
      exact hlower
    -- Upper bound: pointwise estimate with (1 - x)(x - s)^2 ≥ 0
    have hpoint : ∀ i, w i * x i ^ 3
        ≤ w i * ((2 * s + 1) * x i ^ 2 - (s ^ 2 + 2 * s) * x i + s ^ 2) := by
      intro i
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have hnn2 : 0 ≤ (1 - x i) * (x i - s) ^ 2 :=
        mul_nonneg (by linarith [(hx i).2]) (sq_nonneg _)
      have hident : (2 * s + 1) * x i ^ 2 - (s ^ 2 + 2 * s) * x i + s ^ 2 - x i ^ 3
          = (1 - x i) * (x i - s) ^ 2 := by ring
      linarith
    have hsum_le : (∑ i, w i * x i ^ 3)
        ≤ ∑ i, w i * ((2 * s + 1) * x i ^ 2 - (s ^ 2 + 2 * s) * x i + s ^ 2) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    have hsum_eq : (∑ i, w i * ((2 * s + 1) * x i ^ 2 - (s ^ 2 + 2 * s) * x i + s ^ 2))
        = (2 * s + 1) * b - (s ^ 2 + 2 * s) * a + s ^ 2 := by
      have hexp : ∀ i ∈ Finset.univ,
          w i * ((2 * s + 1) * x i ^ 2 - (s ^ 2 + 2 * s) * x i + s ^ 2)
          = (2 * s + 1) * (w i * x i ^ 2) - (s ^ 2 + 2 * s) * (w i * x i)
            + s ^ 2 * (w i) := by
        intro i _; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hm2, hm1, hw1]
      ring
    have hupper_eq : (2 * s + 1) * b - (s ^ 2 + 2 * s) * a + s ^ 2
        = b - (a - b) ^ 2 / (1 - a) := by
      rw [hs_def]
      field_simp
      ring
    refine ⟨hlo, ?_⟩
    rw [hsum_eq, hupper_eq] at hsum_le
    exact hsum_le
  · intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · -- Lower endpoint: support {0, b / a}
      have ha2b_nonneg : 0 ≤ a ^ 2 / b := div_nonneg (sq_nonneg a) hbpos.le
      have ha2b_le_one : a ^ 2 / b ≤ 1 := by
        rw [div_le_one hbpos]; exact hab
      have hba_nonneg : 0 ≤ b / a := div_nonneg hbpos.le ha.le
      have hba_le_one : b / a ≤ 1 := by
        rw [div_le_one ha]; exact hb
      refine ⟨![1 - a ^ 2 / b, a ^ 2 / b], ![0, b / a], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Fin.forall_fin_two]
        constructor
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          linarith
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          exact ha2b_nonneg
      · rw [Fin.forall_fin_two]
        constructor
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          exact ⟨le_refl 0, by norm_num⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          exact ⟨hba_nonneg, hba_le_one⟩
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        ring
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        field_simp
        ring
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        field_simp
        ring
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        field_simp
        ring
    · -- Upper endpoint: support {s, 1}
      set p := (1 - a) ^ 2 / (1 - 2 * a + b) with hp_def
      have hp_nonneg : 0 ≤ p := div_nonneg (sq_nonneg _) hD.le
      have hp_le_one : p ≤ 1 := by
        rw [hp_def, div_le_one hD]
        nlinarith [hab]
      have hs_rel : (1 - a) * s = a - b := by
        rw [hs_def]
        field_simp
      have hps : p * (1 - s) = 1 - a := by
        have h1s : (1 - a) * (1 - s) = 1 - 2 * a + b := by
          rw [hs_def]
          field_simp
          ring
        have hpD : p * (1 - 2 * a + b) = (1 - a) ^ 2 := by
          rw [hp_def]
          exact div_mul_cancel₀ _ hDne
        have key : (p * (1 - s)) * (1 - a) = (1 - a) * (1 - a) := by
          calc (p * (1 - s)) * (1 - a) = p * (1 - 2 * a + b) := by
                rw [← h1s]; ring
            _ = (1 - a) ^ 2 := hpD
            _ = (1 - a) * (1 - a) := by ring
        exact mul_right_cancel₀ h1ane key
      refine ⟨![p, 1 - p], ![s, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Fin.forall_fin_two]
        constructor
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          exact hp_nonneg
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          linarith
      · rw [Fin.forall_fin_two]
        constructor
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          exact ⟨hs_nonneg, hs_le_one⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          exact ⟨by norm_num, le_refl 1⟩
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        ring
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          mul_one]
        calc p * s + (1 - p) = 1 - p * (1 - s) := by ring
          _ = 1 - (1 - a) := by rw [hps]
          _ = a := by ring
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          mul_one, one_pow]
        calc p * s ^ 2 + (1 - p) = 1 - (p * (1 - s)) * (1 + s) := by ring
          _ = 1 - (1 - a) * (1 + s) := by rw [hps]
          _ = b := by linear_combination -hs_rel
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          mul_one, one_pow]
        calc p * s ^ 3 + (1 - p) = 1 - (p * (1 - s)) * (1 + s + s ^ 2) := by ring
          _ = 1 - (1 - a) * (1 + s + s ^ 2) := by rw [hps]
          _ = b - (a - b) ^ 2 / (1 - a) := by
              rw [hs_def]
              field_simp
              ring

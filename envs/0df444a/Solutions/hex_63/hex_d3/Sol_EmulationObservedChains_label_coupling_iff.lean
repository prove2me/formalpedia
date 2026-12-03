-- Prove2me | solution 1 for EmulationObservedChains.label_coupling_iff
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:19:20.083002+00:00
-- url     : https://prove2.me/submissions/fac478aa-0984-40b4-a9f5-57522904bf6f

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.SimpRw

open scoped BigOperators

set_option autoImplicit false

theorem solution (n k : Nat) (label : Fin n → Fin k)
    (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : (∑ i, p i) = 1) (hqsum : (∑ i, q i) = 1)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∃ w : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i, (∑ j, w i j) = p i) ∧ (∀ j, (∑ i, w i j) = q j) ∧
      (∑ i, ∑ j, if label i = label j then 0 else w i j) ≤ ε) ↔
    (∑ c : Fin k, |(∑ i, if label i = c then p i else 0) -
                     (∑ j, if label j = c then q j else 0)|) ≤ 2 * ε := by
  constructor
  · intro h
    obtain ⟨w, hw, hrow, hcol, hm⟩ := h
    have hnecessary (n k : ℕ) (label : Fin n → Fin k)
      (p q : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
      (hw : ∀ i j, 0 ≤ w i j)
      (hrow : ∀ i, (∑ j, w i j) = p i)
      (hcol : ∀ j, (∑ i, w i j) = q j) :
      (∑ c : Fin k, |(∑ i, if label i = c then p i else 0) -
         (∑ j, if label j = c then q j else 0)|) ≤
      2 * (∑ i, ∑ j, if label i = label j then 0 else w i j) := by
      classical
      have hmarg (c : Fin k) :
          (∑ i, if label i = c then p i else 0) -
            (∑ j, if label j = c then q j else 0) =
          ∑ i, ∑ j, ((if label i = c then w i j else 0) -
            (if label j = c then w i j else 0)) := by
        have hP : (∑ i, if label i = c then p i else 0) =
            ∑ i, ∑ j, if label i = c then w i j else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : label i = c
          · simp [h, hrow i]
          · simp [h]
        have hQ : (∑ j, if label j = c then q j else 0) =
            ∑ i, ∑ j, if label j = c then w i j else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          by_cases h : label j = c
          · simp [h, hcol j]
          · simp [h]
        rw [hP, hQ]
        simp only [Finset.sum_sub_distrib]
      have hcell (i j : Fin n) :
          (∑ c : Fin k, |(if label i = c then w i j else 0) -
            (if label j = c then w i j else 0)|) =
          2 * (if label i = label j then 0 else w i j) := by
        by_cases h : label i = label j
        · simp [h]
        · have hh (c : Fin k) :
              |(if label i = c then w i j else 0) -
                (if label j = c then w i j else 0)| =
              (if label i = c then w i j else 0) +
                (if label j = c then w i j else 0) := by
            by_cases hi : label i = c
            · have hj : label j ≠ c := fun hj => h (hi.trans hj.symm)
              simp [hi, hj, abs_of_nonneg (hw i j)]
            · by_cases hj : label j = c
              · simp [hi, hj, abs_of_nonneg (hw i j)]
              · simp [hi, hj]
          simp_rw [hh]
          simp [Finset.sum_add_distrib, h, two_mul]
      calc
        (∑ c : Fin k, |(∑ i, if label i = c then p i else 0) -
            (∑ j, if label j = c then q j else 0)|) =
            ∑ c : Fin k, |∑ i, ∑ j,
              ((if label i = c then w i j else 0) -
                (if label j = c then w i j else 0))| := by simp_rw [hmarg]
        _ ≤ ∑ c : Fin k, ∑ i, ∑ j,
            |(if label i = c then w i j else 0) -
              (if label j = c then w i j else 0)| := by
          apply Finset.sum_le_sum
          intro c hc
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum (fun i hi => Finset.abs_sum_le_sum_abs _ _))
        _ = ∑ i, ∑ j, ∑ c : Fin k,
            |(if label i = c then w i j else 0) -
              (if label j = c then w i j else 0)| := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
        _ = ∑ i, ∑ j, 2 * (if label i = label j then 0 else w i j) := by
          simp_rw [hcell]
        _ = 2 * (∑ i, ∑ j, if label i = label j then 0 else w i j) := by
          simp_rw [Finset.mul_sum]
    have hh := hnecessary n k label p q w hw hrow hcol
    linarith
  · intro hdist
    classical
    let P : Fin k → ℝ := fun c => ∑ i, if label i = c then p i else 0
    let Q : Fin k → ℝ := fun c => ∑ i, if label i = c then q i else 0
    let T : Fin k → ℝ := fun c => max (P c) (Q c)
    have hP : ∀ c, 0 ≤ P c := by
      intro c
      exact Finset.sum_nonneg fun i hi => by split_ifs <;> simp_all
    have hQ : ∀ c, 0 ≤ Q c := by
      intro c
      exact Finset.sum_nonneg fun i hi => by split_ifs <;> simp_all
    have hT : ∀ c, 0 ≤ T c := fun c => le_trans (hP c) (le_max_left _ _)
    have hPsum : (∑ c, P c) = 1 := by
      calc
        (∑ c, P c) = ∑ i, p i := by
          dsimp [P]
          rw [Finset.sum_comm]
          simp
        _ = 1 := hpsum
    have hQsum : (∑ c, Q c) = 1 := by
      calc
        (∑ c, Q c) = ∑ i, q i := by
          dsimp [Q]
          rw [Finset.sum_comm]
          simp
        _ = 1 := hqsum
    have hgroup (f : Fin n → ℝ) (b : Fin k → ℝ) :
        (∑ i, f i * b (label i)) =
          ∑ c, (∑ i, if label i = c then f i else 0) * b c := by
      symm
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simp [ite_mul]
    let G : Fin n → Fin n → ℝ :=
      fun i j => if label i = label j then p i * q j / T (label i) else 0
    have hG : ∀ i j, 0 ≤ G i j := by
      intro i j
      dsimp [G]
      split_ifs
      · exact div_nonneg (mul_nonneg (hp i) (hq j)) (hT _)
      · rfl
    have hG_row : ∀ i, (∑ j, G i j) = p i * Q (label i) / T (label i) := by
      intro i
      simp only [Q, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp [G]
      by_cases hij : label i = label j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    have hG_col : ∀ j, (∑ i, G i j) = P (label j) * q j / T (label j) := by
      intro j
      simp only [P, Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [G]
      by_cases hij : label i = label j
      · simp [hij]
      · simp [hij]
    have hG_row_le : ∀ i, (∑ j, G i j) ≤ p i := by
      intro i
      rw [hG_row]
      by_cases ht : T (label i) = 0
      · simp [ht, hp i]
      · have htpos : 0 < T (label i) := lt_of_le_of_ne (hT _) (Ne.symm ht)
        apply (div_le_iff₀ htpos).2
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hp i)
    have hG_col_le : ∀ j, (∑ i, G i j) ≤ q j := by
      intro j
      rw [hG_col]
      by_cases ht : T (label j) = 0
      · simp [ht, hq j]
      · have htpos : 0 < T (label j) := lt_of_le_of_ne (hT _) (Ne.symm ht)
        apply (div_le_iff₀ htpos).2
        simpa [mul_comm] using mul_le_mul_of_nonneg_right (le_max_left (P (label j)) (Q (label j))) (hq j)
    have hminEq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
        a * (b / max a b) = min a b := by
      by_cases hab : a ≤ b
      · rw [max_eq_right hab, min_eq_left hab]
        by_cases hb0 : b = 0
        · have ha0 : a = 0 := le_antisymm (by simpa [hb0] using hab) ha
          simp [ha0]
        · simp [hb0]
      · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
        rw [max_eq_left hba, min_eq_right hba]
        have ha0 : a ≠ 0 := by intro he; simp [he] at hab; linarith
        field_simp
    have hG_total : (∑ i, ∑ j, G i j) = ∑ c, min (P c) (Q c) := by
      calc
        (∑ i, ∑ j, G i j) = ∑ i, p i * (Q (label i) / T (label i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hG_row, mul_div_assoc]
        _ = ∑ c, P c * (Q c / T c) := hgroup p (fun c => Q c / T c)
        _ = ∑ c, min (P c) (Q c) := by
          apply Finset.sum_congr rfl
          intro c hc
          exact hminEq (P c) (Q c) (hP c) (hQ c)
    have habs (a b : ℝ) : |a - b| = a + b - 2 * min a b := by
      by_cases hab : a ≤ b
      · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
      · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
        rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
        ring
    have hdistEq : (∑ c, |P c - Q c|) = 2 * (1 - ∑ c, min (P c) (Q c)) := by
      simp_rw [habs]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hPsum, hQsum]
      ring
    let R : Fin n → ℝ := fun i => p i - ∑ j, G i j
    let S : Fin n → ℝ := fun j => q j - ∑ i, G i j
    let D : ℝ := ∑ i, R i
    have hR : ∀ i, 0 ≤ R i := fun i => sub_nonneg.mpr (hG_row_le i)
    have hS : ∀ j, 0 ≤ S j := fun j => sub_nonneg.mpr (hG_col_le j)
    have hD : 0 ≤ D := Finset.sum_nonneg fun i hi => hR i
    have hDval : D = 1 - ∑ c, min (P c) (Q c) := by
      dsimp [D, R]
      rw [Finset.sum_sub_distrib, hpsum, hG_total]
    have hSsum : (∑ j, S j) = D := by
      dsimp [S, D, R]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hpsum, hqsum]
      rw [Finset.sum_comm]
    have hDle : D ≤ ε := by
      change (∑ c, |P c - Q c|) ≤ 2 * ε at hdist
      rw [hdistEq] at hdist
      rw [hDval]
      linarith
    have hResidual_row : ∀ i, (∑ j, R i * S j / D) = R i := by
      intro i
      rw [← Finset.sum_div, ← Finset.mul_sum, hSsum]
      by_cases hd0 : D = 0
      · have hri : R i = 0 := by
          have hh : R i ≤ D := Finset.single_le_sum (fun j hj => hR j) (Finset.mem_univ i)
          exact le_antisymm (by simpa [hd0] using hh) (hR i)
        simp [hri]
      · exact mul_div_cancel_right₀ (R i) hd0
    have hResidual_col : ∀ j, (∑ i, R i * S j / D) = S j := by
      intro j
      rw [← Finset.sum_div, ← Finset.sum_mul]
      change D * S j / D = S j
      by_cases hd0 : D = 0
      · have hsj : S j = 0 := by
          have hh : S j ≤ ∑ i, S i := Finset.single_le_sum (fun i hi => hS i) (Finset.mem_univ j)
          rw [hSsum, hd0] at hh
          exact le_antisymm hh (hS j)
        simp [hsj]
      · simpa [mul_comm] using mul_div_cancel_right₀ (S j) hd0
    let w : Fin n → Fin n → ℝ := fun i j => G i j + R i * S j / D
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact add_nonneg (hG i j) (div_nonneg (mul_nonneg (hR i) (hS j)) hD)
    · intro i
      dsimp [w]
      rw [Finset.sum_add_distrib, hResidual_row]
      dsimp [R]
      ring
    · intro j
      dsimp [w]
      rw [Finset.sum_add_distrib, hResidual_col]
      dsimp [S]
      ring
    · calc
        (∑ i, ∑ j, if label i = label j then 0 else w i j) ≤
            ∑ i, ∑ j, R i * S j / D := by
          apply Finset.sum_le_sum
          intro i hi
          apply Finset.sum_le_sum
          intro j hj
          by_cases hij : label i = label j
          · simp only [if_pos hij]
            exact div_nonneg (mul_nonneg (hR i) (hS j)) hD
          · simp [w, G, hij]
        _ = D := by
          simp_rw [hResidual_row]
          rfl
        _ ≤ ε := hDle

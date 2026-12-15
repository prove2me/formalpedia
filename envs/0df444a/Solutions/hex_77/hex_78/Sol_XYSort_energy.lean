-- Prove2me | solution 1 for XYSort.energy
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T19:40:44.93495+00:00
-- url     : https://prove2.me/submissions/a54123ad-46c8-4e67-b6ac-1598a2259a05

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution {m q : ℕ} (F : Fin m → Fin q → ℝ)
    (w : Fin m → ℝ) (z : Fin q → ℝ) (r : Fin m → ℝ)
    (hr : ∀ i, r i = 1 - w i * ∑ j, F i j * z j)
    (hn : ∀ j, z j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * z k)) = ∑ i, F i j * w i) :
    (∀ j, (∑ i, F i j * w i * r i) = z j) ∧
    (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ≤ m ∧
    (∑ i, r i) = (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ∧
    ∀ (u : Fin q → ℝ) (x b : Fin m → ℝ) (η R : ℝ),
      (∀ i, x i = ∑ j, F i j * u j) → (∀ i, 1 ≤ x i) →
      (∀ i, 0 ≤ w i) → (∀ i, b i ≤ r i) → 0 ≤ η →
      (∀ j, |u j| ≤ R) → (m : ℝ) * q ≤ R ^ 2 →
      (∑ i, w i * (1 + η * b i) * x i) ≤ (∑ i, w i * x i) + η * R ^ 2 := by
  have normal (j : Fin q) : (∑ i, F i j * w i * r i) = z j := by
    calc
      _ = ∑ i, (F i j * w i - F i j * w i ^ 2 * (∑ k, F i k * z k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hr i]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← hn]; exact add_sub_cancel_right _ _
  have dot (u : Fin q → ℝ) :
      (∑ i, w i * r i * (∑ j, F i j * u j)) = ∑ j, z j * u j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← normal j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ident : (∑ i, r i) = (∑ i, r i ^ 2) + (∑ j, z j ^ 2) := by
    calc
      _ = ∑ i, (r i ^ 2 + w i * r i * (∑ j, F i j * z j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hr i]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, dot z]; simp_rw [sq]
  have nz : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have nr : 0 ≤ ∑ i, r i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have bound : (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ≤ m := by
    have h : (∑ i, 2 * r i) ≤ ∑ i, (1 + r i ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (1 - r i)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    linarith
  refine ⟨normal, bound, ident, ?_⟩
  intro u x b η R hx hpos hw hb hη hu hsize
  have ub : (∑ j, u j ^ 2) ≤ (q : ℝ) * R ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin q, R ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs (u j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu j) _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have db : (∑ j, z j * u j) ^ 2 ≤ (R ^ 2) ^ 2 := by
    calc
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z u
      _ ≤ (m : ℝ) * ((q : ℝ) * R ^ 2) := mul_le_mul (by linarith) ub
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← mul_assoc, sq (R ^ 2)]; exact mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
  have db' : (∑ j, z j * u j) ≤ R ^ 2 := by nlinarith [sq_nonneg R]
  calc
    _ ≤ ∑ i, (w i * x i + η * (w i * r i * x i)) := by
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left (hb i)
        (mul_nonneg (mul_nonneg hη (hw i)) (show 0 ≤ x i by linarith [hpos i]))
      linarith
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hη
      simp_rw [hx, dot u]
      exact db'

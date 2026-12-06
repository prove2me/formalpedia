-- Prove2me | solution 1 for PvsNP.upper_unitriangular_ordered_product_expansion_truncates
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:31:10.398754+00:00
-- url     : https://prove2.me/submissions/d4040580-dc4e-497d-92f4-d29b74efff73

import Mathlib

namespace PvsNP.UnitriangularOrderedProducts

open scoped BigOperators

private theorem mul_map_sum {S X : Type*} [Semiring S]
    (a : S) (values : List X) (f : X → S) :
    a * (values.map f).sum = (values.map fun x => a * f x).sum := by
  induction values with
  | nil => simp
  | cons x rest ih => simp [mul_add, ih]

/-- Distributing the factors `1 + a` keeps each chosen sublist in input order. -/
theorem ordered_expansion {S : Type*} [Semiring S] (values : List S) :
    (values.map fun a => 1 + a).prod = (values.sublists'.map List.prod).sum := by
  induction values with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sublists'_cons, List.map_append,
        List.sum_append, List.map_map]
      rw [ih, add_mul, one_mul, mul_map_sum]
      rfl

private theorem sum_map_filter_of_zero {S X : Type*} [AddMonoid S]
    (values : List X) (keep : X → Bool) (f : X → S)
    (discard : ∀ x ∈ values, keep x = false → f x = 0) :
    (values.map f).sum = ((values.filter keep).map f).sum := by
  induction values with
  | nil => simp
  | cons x rest ih =>
      have tail := ih (fun y hy => discard y (List.mem_cons_of_mem x hy))
      cases mark : keep x
      · simp [mark, discard x (List.mem_cons_self) mark, tail]
      · simp [mark, tail]

variable {R : Type*} [Semiring R] {n : ℕ}

/-- All nonzero entries move at least `distance` positions above the diagonal. -/
def HasGap (distance : ℕ) (matrix : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, j.val < i.val + distance → matrix i j = 0

theorem gap_mul {a b : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (ha : HasGap a A) (hb : HasGap b B) : HasGap (a + b) (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val < i.val + a
  · rw [ha i k hk, zero_mul]
  · rw [hb k j (by omega), mul_zero]

theorem gap_prod (values : List (Matrix (Fin n) (Fin n) R))
    (strict : ∀ A ∈ values, HasGap 1 A) : HasGap values.length values.prod := by
  induction values with
  | nil =>
      intro i j hij
      have hne : i ≠ j := by
        intro heq
        subst j
        simp at hij
      simpa using (Matrix.one_apply_ne hne : (1 : Matrix (Fin n) (Fin n) R) i j = 0)
  | cons A rest ih =>
      have h := gap_mul (strict A List.mem_cons_self)
        (ih fun B hB => strict B (List.mem_cons_of_mem A hB))
      simpa only [Nat.add_comm 1, List.length_cons, List.prod_cons] using h

theorem prod_zero_of_long (values : List (Matrix (Fin n) (Fin n) R))
    (strict : ∀ A ∈ values, HasGap 1 A) (long : n ≤ values.length) :
    values.prod = 0 := by
  ext i j
  exact (gap_prod values strict) i j (by have := j.isLt; omega)

/-- In dimension `n`, only chronological selections of fewer than `n` factors survive. -/
theorem unitriangular_product_truncates
    (values : List (Matrix (Fin n) (Fin n) R))
    (strict : ∀ A ∈ values, ∀ i j, j ≤ i → A i j = 0) :
    (values.map fun A => 1 + A).prod =
      ((values.sublists'.filter fun selection => decide (selection.length < n)).map
        List.prod).sum := by
  rw [ordered_expansion]
  apply sum_map_filter_of_zero
  intro chosen hchosen discarded
  apply prod_zero_of_long
  · intro A hA i j hij
    exact strict A ((List.mem_sublists'.mp hchosen).subset hA) i j (by
      change j.val ≤ i.val
      omega)
  · exact Nat.le_of_not_gt (by simpa using discarded)

end PvsNP.UnitriangularOrderedProducts

theorem solution {R : Type} [Semiring R] {n : ℕ}
    (values : List (Matrix (Fin n) (Fin n) R))
    (strict : ∀ A ∈ values, ∀ i j, j ≤ i → A i j = 0) :
    (values.map fun A => 1 + A).prod =
      ((values.sublists'.filter fun selection => decide (selection.length < n)).map
        List.prod).sum := by
  exact PvsNP.UnitriangularOrderedProducts.unitriangular_product_truncates values strict

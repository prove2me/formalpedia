-- Prove2me | solution 1 for MindUpload.QuantizedWork.sharpTotalFromRoundedNonnegativeCounters
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:20:41.284057+00:00
-- url     : https://prove2.me/submissions/ad4ced21-6a61-4e0f-b847-5db23a4ccdf8

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open scoped BigOperators

theorem solution {n : ℕ} (q : Fin n → ℤ)
    (r : ℤ) (hr : 0 ≤ r) (hq : ∀ i, 0 ≤ q i) :
    let m := 2*r+1
    let good := fun x : Fin n → ℤ =>
      ∀ i, 0 ≤ x i ∧ m*q i-r ≤ x i ∧ x i ≤ m*q i+r
    let total := fun x : Fin n → ℤ => ∑ i, x i
    let S := ∑ i, q i
    let K := ((Finset.univ.filter (fun i => 0 < q i)).card : ℤ)
    let lower := m*S-r*K
    let upper := m*S+r*(n:ℤ)
    (∀ x, good x → lower ≤ total x ∧ total x ≤ upper) ∧
    (∃ x, good x ∧ total x = lower) ∧ (∃ x, good x ∧ total x = upper) := by
  dsimp only
  let m : ℤ := 2 * r + 1
  let lo : Fin n → ℤ := fun i => if q i = 0 then 0 else m * q i - r
  let hi : Fin n → ℤ := fun i => m * q i + r
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have hpos (i : Fin n) (h : q i ≠ 0) : 0 < q i :=
    lt_of_le_of_ne (hq i) (Ne.symm h)
  have hlo_good (i : Fin n) :
      0 ≤ lo i ∧ m * q i - r ≤ lo i ∧ lo i ≤ m * q i + r := by
    by_cases h : q i = 0
    · simp only [lo, h, if_true, mul_zero]
      constructor
      · exact le_refl 0
      · constructor <;> linarith
    · have hqi : 1 ≤ q i := Int.add_one_le_iff.mpr (hpos i h)
      have hmqi : m ≤ m * q i := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hqi hm
      simp only [lo, if_neg h]
      dsimp [m] at hmqi ⊢
      constructor
      · linarith
      · constructor
        · exact le_refl _
        · linarith
  have hhi_good (i : Fin n) :
      0 ≤ hi i ∧ m * q i - r ≤ hi i ∧ hi i ≤ m * q i + r := by
    dsimp [hi]
    refine ⟨add_nonneg (mul_nonneg hm (hq i)) hr, ?_, le_refl _⟩
    linarith
  have hlo_formula (i : Fin n) :
      lo i = m * q i - (if 0 < q i then r else 0) := by
    by_cases h : q i = 0
    · simp [lo, h]
    · simp [lo, h, hpos i h]
  have hcorrection :
      (∑ i : Fin n, if 0 < q i then r else 0) =
        r * ((Finset.univ.filter (fun i => 0 < q i)).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  have hlo_sum :
      (∑ i, lo i) = m * (∑ i, q i) -
        r * ((Finset.univ.filter (fun i => 0 < q i)).card : ℤ) := by
    simp_rw [hlo_formula]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcorrection]
  have hhi_sum : (∑ i, hi i) = m * (∑ i, q i) + r * (n : ℤ) := by
    simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm (n : ℤ) r]
  refine ⟨?_, ⟨lo, hlo_good, hlo_sum⟩, ⟨hi, hhi_good, hhi_sum⟩⟩
  intro x hx
  constructor
  · calc
      m * (∑ i, q i) - r * ((Finset.univ.filter (fun i => 0 < q i)).card : ℤ) =
          ∑ i, lo i := hlo_sum.symm
      _ ≤ ∑ i, x i := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : q i = 0
        · simpa only [lo, if_pos h] using (hx i).1
        · simpa only [lo, if_neg h] using (hx i).2.1
  · calc
      (∑ i, x i) ≤ ∑ i, hi i := by
        exact Finset.sum_le_sum fun i _ => (hx i).2.2
      _ = m * (∑ i, q i) + r * (n : ℤ) := hhi_sum

#print axioms solution

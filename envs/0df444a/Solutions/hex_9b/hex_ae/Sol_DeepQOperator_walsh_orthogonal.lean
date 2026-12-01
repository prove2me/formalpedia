-- Prove2me | solution 1 for DeepQOperator.walsh_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:35:37.39416+00:00
-- url     : https://prove2.me/submissions/664ddf88-8975-4685-9825-784992cec5dd

import Mathlib
import Definitions.hex_a6.hex_45.Def_DeepQOperator_Family

open Finset

namespace Sol_DQ_walsh_orthogonal
open DeepQOperator

/-- Walsh word on naturals. -/
noncomputable def W (r i v : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((Finset.range r).filter (fun k => (i.testBit k && v.testBit k) = true)).card

lemma walsh_eq (r i : ℕ) (v : Fin (2 ^ r)) : walsh r i v = W r i v := rfl

lemma W_sq (r i v : ℕ) : W r i v * W r i v = 1 := by
  unfold W; rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma W_cases (r i v : ℕ) : W r i v = 1 ∨ W r i v = -1 := by
  unfold W; exact neg_one_pow_eq_or ℝ _

lemma W_succ (r i v : ℕ) :
    W (r + 1) i v = W r i v * (if (i.testBit r && v.testBit r) = true then -1 else 1) := by
  unfold W
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), pow_succ]
  · simp

lemma W_low (r i v : ℕ) (hv : v < 2 ^ r) :
    W (r + 1) i v = W r i v := by
  rw [W_succ, Nat.testBit_eq_false_of_lt hv]; simp

lemma W_high (r i v : ℕ) (hv : v < 2 ^ r) :
    W (r + 1) i (2 ^ r + v) = W r i v * (if i.testBit r = true then -1 else 1) := by
  rw [W_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hv]
  congr 1
  · unfold W
    congr 2
    apply Finset.filter_congr
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.testBit_two_pow_add_gt hk]
  · simp

lemma sum_W (r i j : ℕ) :
    ∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v =
      if (∀ k < r, i.testBit k = j.testBit k) then (2 ^ r : ℝ) else 0 := by
  induction r with
  | zero => simp [W]
  | succ r ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have h1 : ∑ v ∈ Finset.range (2 ^ r), W (r + 1) i v * W (r + 1) j v
        = ∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v := by
      apply Finset.sum_congr rfl
      intro v hv; rw [Finset.mem_range] at hv
      rw [W_low _ _ _ hv, W_low _ _ _ hv]
    have h2 : ∑ v ∈ Finset.range (2 ^ r), W (r + 1) i (2 ^ r + v) * W (r + 1) j (2 ^ r + v)
        = (∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v) *
          ((if i.testBit r = true then -1 else 1) * (if j.testBit r = true then -1 else 1)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv; rw [Finset.mem_range] at hv
      rw [W_high _ _ _ hv, W_high _ _ _ hv]; ring
    rw [h1, h2, ih]
    have key : (∀ k < r + 1, i.testBit k = j.testBit k) ↔
        ((∀ k < r, i.testBit k = j.testBit k) ∧ i.testBit r = j.testBit r) := by
      constructor
      · intro h; exact ⟨fun k hk => h k (by omega), h r (by omega)⟩
      · rintro ⟨h, h'⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
        · exact h k hk
        · subst hk; exact h'
    by_cases hA : ∀ k < r, i.testBit k = j.testBit k
    · by_cases hB : i.testBit r = j.testBit r
      · rw [if_pos hA, if_pos (key.mpr ⟨hA, hB⟩), hB]; split_ifs <;> ring
      · rw [if_pos hA, if_neg (fun h => hB (key.mp h).2)]
        cases hi : i.testBit r <;> cases hj : j.testBit r <;> simp_all
    · rw [if_neg hA, if_neg (fun h => hA (key.mp h).1)]; ring

lemma exists_bit_ne (r i j : ℕ) (hi : i < 2 ^ r) (hj : j < 2 ^ r) (hij : i ≠ j) :
    ¬ ∀ k < r, i.testBit k = j.testBit k := by
  intro h
  apply hij
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < r
  · exact h k hk
  · have h2 : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

theorem orth (r i j : ℕ) (hi : i < 2 ^ r) (hj : j < 2 ^ r) (hij : i ≠ j) :
    ∑ v : Fin (2 ^ r), walsh r i v * walsh r j v = 0 := by
  simp only [walsh_eq]
  rw [Fin.sum_univ_eq_sum_range (fun v => W r i v * W r j v), sum_W,
    if_neg (exists_bit_ne r i j hi hj hij)]

theorem norm_sq (r i : ℕ) : ∑ v : Fin (2 ^ r), walsh r i v * walsh r i v = (2 ^ r : ℝ) := by
  simp only [walsh_eq, W_sq]; simp

lemma abs_sub_eq (x y : ℝ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    |x - y| = 1 - x * y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem l1 (r i j : ℕ) (hi : i < 2 ^ r) (hj : j < 2 ^ r) (hij : i ≠ j) :
    ∑ v : Fin (2 ^ r), |walsh r i v - walsh r j v| = (2 ^ r : ℝ) := by
  have : ∀ v : Fin (2 ^ r), |walsh r i v - walsh r j v| = 1 - walsh r i v * walsh r j v :=
    fun v => abs_sub_eq _ _ (W_cases _ _ _) (W_cases _ _ _)
  simp only [this, Finset.sum_sub_distrib, orth r i j hi hj hij]
  simp

end Sol_DQ_walsh_orthogonal

open Finset in
open DeepQOperator in
theorem solution :
    (∀ r i j : ℕ, i < 2 ^ r → j < 2 ^ r → i ≠ j →
      ∑ v : Fin (2 ^ r), walsh r i v * walsh r j v = 0) ∧
    (∀ r i : ℕ, ∑ v : Fin (2 ^ r), walsh r i v * walsh r i v = (2 ^ r : ℝ)) ∧
    (∀ r i j : ℕ, i < 2 ^ r → j < 2 ^ r → i ≠ j →
      ∑ v : Fin (2 ^ r), |walsh r i v - walsh r j v| = (2 ^ r : ℝ)) :=
  ⟨Sol_DQ_walsh_orthogonal.orth, Sol_DQ_walsh_orthogonal.norm_sq, Sol_DQ_walsh_orthogonal.l1⟩

-- Prove2me | solution 1 for Hsu2026.scrambling_pair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:35:36.665457+00:00
-- url     : https://prove2.me/submissions/e28b8d07-3e3f-4af9-8a58-54a573dc1a6c

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

lemma const_row_stoch {n : ℕ} (c : Fin n) (A : Mat n)
    (hA : ∀ i j, A i j = if j = c then (1 : ℝ) else 0) : IsStochastic A := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [hA]; split_ifs <;> norm_num
  · simp [hA]

lemma const_row_pow {n : ℕ} (c : Fin n) (A : Mat n)
    (hA : ∀ i j, A i j = if j = c then (1 : ℝ) else 0) (L : ℕ) (hL : 1 ≤ L) : A ^ L = A := by
  have hidem : A * A = A := by
    ext i j
    simp [Matrix.mul_apply, hA]
  induction L with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · rw [pow_succ, ih h, hidem]

lemma const_row_consequent {n : ℕ} (c : Fin n) (A : Mat n)
    (hA : ∀ i j, A i j = if j = c then (1 : ℝ) else 0) (i : Fin n) :
    consequent A {i} = {c} := by
  ext j
  simp only [consequent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    exists_eq_left, hA]
  split_ifs with h <;> simp [h]

theorem solution {n : ℕ} (hn : 2 ≤ n) :
    let A : Mat n := fun _ j => if j = ⟨0, by omega⟩ then 1 else 0
    let B : Mat n := fun _ j => if j = ⟨1, by omega⟩ then 1 else 0
    IsScrambling A ∧ IsScrambling B ∧ (∀ L, 1 ≤ L → A ^ L = A ∧ B ^ L = B) ∧
      (∀ L, 1 ≤ L → ∀ i j l, ¬ (0 < (A ^ L) i l ∧ 0 < (B ^ L) j l)) ∧
      ¬ IsCrossSarymsakov ({A, B} : Set (Mat n)) := by
  intro A B
  have hA : ∀ i j, A i j = if j = ⟨0, by omega⟩ then (1 : ℝ) else 0 := fun _ _ => rfl
  have hB : ∀ i j, B i j = if j = ⟨1, by omega⟩ then (1 : ℝ) else 0 := fun _ _ => rfl
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨⟨const_row_stoch _ A hA, fun i j => ⟨⟨0, by omega⟩, by simp [hA], by simp [hA]⟩⟩,
    ⟨const_row_stoch _ B hB, fun i j => ⟨⟨1, by omega⟩, by simp [hB], by simp [hB]⟩⟩,
    fun L hL => ⟨const_row_pow _ A hA L hL, const_row_pow _ B hB L hL⟩, ?_, ?_⟩
  · intro L hL i j l ⟨h1, h2⟩
    rw [const_row_pow _ A hA L hL, hA i l] at h1
    rw [const_row_pow _ B hB L hL, hB j l] at h2
    by_cases e1 : l = ⟨0, by omega⟩
    · by_cases e2 : l = ⟨1, by omega⟩
      · exact hne (e1.symm.trans e2)
      · rw [if_neg e2] at h2; exact lt_irrefl _ h2
    · rw [if_neg e1] at h1; exact lt_irrefl _ h1
  · rintro ⟨-, -, h⟩
    obtain ⟨hi, -⟩ := h A (by simp) B (by simp)
    obtain ⟨x, hx⟩ := hi ⟨0, by omega⟩
    rw [const_row_consequent _ A hA, const_row_consequent _ B hB, Finset.mem_inter,
      Finset.mem_singleton, Finset.mem_singleton] at hx
    exact hne (hx.1.symm.trans hx.2)

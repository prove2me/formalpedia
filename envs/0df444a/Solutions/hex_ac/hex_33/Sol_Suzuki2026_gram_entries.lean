-- Prove2me | solution 1 for Suzuki2026.gram_entries
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:14:00.651582+00:00
-- url     : https://prove2.me/submissions/30c583d0-0f1f-478d-a2cf-cb41c48d627e

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib
open Suzuki2026

open Matrix

theorem solution {n : ℕ} (x y : Bits n) :
    (1 + J n) x x = 1 ∧
    (∀ i, (1 + J n) x (flip x i) = eta i x / (Real.sqrt n : ℂ)) ∧
    (2 ≤ hamming x y → (1 + J n) x y = 0) := by
  have fl_self : ∀ (y : Bits n) (k : Fin n), Suzuki2026.flip y k k = !y k := by
    intro y k; simp [Suzuki2026.flip]
  have fl_ne : ∀ (y : Bits n) (k j : Fin n), j ≠ k → Suzuki2026.flip y k j = y j := by
    intro y k j h; simp [Suzuki2026.flip, Function.update_of_ne h]
  have flip_ne_self : ∀ (y : Bits n) (k : Fin n), y ≠ Suzuki2026.flip y k := by
    intro y k h
    have := congrFun h k
    rw [fl_self] at this
    cases hy : y k <;> simp [hy] at this
  have ham1 : ∀ (y : Bits n) (k : Fin n), hamming (Suzuki2026.flip y k) y = 1 := by
    intro y k
    unfold hamming
    rw [Finset.card_eq_one]
    refine ⟨k, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; by_contra hj; exact h (fl_ne y k j hj)
    · rintro rfl; rw [fl_self]; cases y j <;> simp
  have Japp : ∀ y z : Bits n, Suzuki2026.J n y z = ((Real.sqrt n)⁻¹ : ℂ) * ∑ k, T k y z := by
    intro y z; simp [Suzuki2026.J, Matrix.sum_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.add_apply, Japp]
    simp [T, Ne.symm (flip_ne_self _ _), flip_ne_self]
  · intro i
    rw [Matrix.add_apply, Japp, Matrix.one_apply_ne (flip_ne_self x i)]
    have hT : ∀ k, T k x (Suzuki2026.flip x i) = if k = i then eta i x else 0 := by
      intro k
      unfold T
      by_cases hk : k = i
      · subst hk
        have hx : x = Suzuki2026.flip (Suzuki2026.flip x k) k := by
          funext j
          by_cases hj : j = k
          · subst hj; rw [fl_self, fl_self]; simp
          · rw [fl_ne _ _ _ hj, fl_ne _ _ _ hj]
        rw [if_pos hx, if_pos rfl]
        unfold eta prefixOnes
        congr 2
        ext k'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [fl_ne _ _ _ (ne_of_lt h1)] at h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [fl_ne _ _ _ (ne_of_lt h1)]⟩
      · rw [if_neg hk, if_neg]
        intro hx
        have := congrFun hx i
        rw [fl_ne _ _ _ (Ne.symm hk), fl_self] at this
        cases hxi : x i <;> simp [hxi] at this
    simp only [hT, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add]
    ring
  · intro hxy
    have hne : x ≠ y := by rintro rfl; simp [hamming] at hxy
    rw [Matrix.add_apply, Japp, Matrix.one_apply_ne hne]
    have hT : ∀ k, T k x y = 0 := by
      intro k
      unfold T
      rw [if_neg]
      rintro rfl
      rw [ham1] at hxy
      omega
    simp [hT]



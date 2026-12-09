-- Prove2me | solution 1 for Suzuki2026.square_face
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:11:21.540754+00:00
-- url     : https://prove2.me/submissions/a46da65f-0c48-4b90-9c93-60955d552ada

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib
open Suzuki2026

open Matrix

theorem solution {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Bits n) :
    eta i x * eta j (flip x i) = -(eta j x * eta i (flip x j)) := by
  have key1 : ∀ (a k : Fin n) (y : Bits n), ¬ a < k → eta k (flip y a) = eta k y := by
    intro a k y hk
    unfold eta prefixOnes
    congr 2
    ext k'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : k' < k → k' ≠ a := fun h1 h2 => hk (h2 ▸ h1)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rwa [Suzuki2026.flip, Function.update_of_ne (hne h1)] at h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rwa [Suzuki2026.flip, Function.update_of_ne (hne h1)]
  have key2 : ∀ (a k : Fin n) (y : Bits n), a < k → eta k (flip y a) = - eta k y := by
    intro a k y hk
    unfold eta prefixOnes
    set A := Finset.univ.filter (fun k' : Fin n => k' < k ∧ y k' = true) with hA
    set B := Finset.univ.filter (fun k' : Fin n => k' < k ∧ flip y a k' = true) with hB
    cases hy : y a
    · have hAB : B = insert a A := by
        ext k'
        simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases h : k' = a
        · subst h; simp [Suzuki2026.flip, hy, hk]
        · simp [Suzuki2026.flip, Function.update_of_ne h, h]
      have ha : a ∉ A := by simp [hA, hy]
      rw [hAB, Finset.card_insert_of_notMem ha, pow_succ]
      ring
    · have hAB : A = insert a B := by
        ext k'
        simp only [hA, hB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases h : k' = a
        · subst h; simp [Suzuki2026.flip, hy, hk]
        · simp [Suzuki2026.flip, Function.update_of_ne h, h]
      have ha : a ∉ B := by simp [hB, Suzuki2026.flip, hy]
      rw [hAB, Finset.card_insert_of_notMem ha, pow_succ]
      ring
  rcases lt_or_gt_of_ne hij with h | h
  · rw [key2 i j x h, key1 j i x (lt_asymm h)]
    ring
  · rw [key1 i j x (lt_asymm h), key2 j i x h]
    ring



-- Prove2me | solution 2 for LefebvreLemmas.geo_grid_pigeonhole_unit_cube
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:50:36.248749+00:00
-- url     : https://prove2.me/submissions/08906c74-d39f-40ab-a3a3-f437752bcff4

import Mathlib

set_option autoImplicit false

theorem solution (n d : ℕ) (hn : 0 < n) (p : Fin (n ^ d + 1) → Fin d → ℝ)
    (hp : ∀ i k, 0 ≤ p i k ∧ p i k ≤ 1) :
    ∃ i j, i ≠ j ∧ ∀ k, |p i k - p j k| ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let c : ℝ → Fin n := fun t => ⟨min (⌊t * n⌋₊) (n - 1), by omega⟩
  have hc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ((c t : ℕ) : ℝ) ≤ t * n ∧ t * n ≤ ((c t : ℕ) : ℝ) + 1 := by
    intro t ht0 ht1
    have htn : 0 ≤ t * n := by positivity
    simp only [c]
    rcases le_total (⌊t * n⌋₊) (n - 1) with h | h
    · rw [min_eq_left h]
      exact ⟨Nat.floor_le htn, (Nat.lt_floor_add_one _).le⟩
    · rw [min_eq_right h]
      have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
      refine ⟨?_, ?_⟩
      · calc ((n - 1 : ℕ) : ℝ) ≤ (⌊t * n⌋₊ : ℝ) := by exact_mod_cast h
          _ ≤ t * n := Nat.floor_le htn
      · rw [hn1]
        nlinarith
  let f : Fin (n ^ d + 1) → (Fin d → Fin n) := fun i k => c (p i k)
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  refine ⟨i, j, hij, fun k => ?_⟩
  have h := congrFun hf k
  simp only [f] at h
  obtain ⟨a1, a2⟩ := hc (p i k) (hp i k).1 (hp i k).2
  obtain ⟨b1, b2⟩ := hc (p j k) (hp j k).1 (hp j k).2
  rw [h] at a1 a2
  have hab : |(p i k - p j k) * n| ≤ 1 := abs_le.2 ⟨by rw [sub_mul]; linarith,
    by rw [sub_mul]; linarith⟩
  rw [abs_mul, abs_of_pos hn'] at hab
  rw [le_div_iff₀ hn']
  exact hab

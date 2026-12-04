-- Prove2me | solution 1 for LefebvreLemmas.geo_grid_pigeonhole_unit_cube
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:49:07.93659+00:00
-- url     : https://prove2.me/submissions/89e112eb-bfde-408f-a78a-168587d8671b

import Mathlib

set_option autoImplicit false
theorem solution (n d : ℕ) (hn : 0 < n) (p : Fin (n ^ d + 1) → Fin d → ℝ)
    (hp : ∀ i k, 0 ≤ p i k ∧ p i k ≤ 1) :
    ∃ i j, i ≠ j ∧ ∀ k, |p i k - p j k| ≤ 1 / n := by
  classical
  let cell (x : ℝ) : Fin n := ⟨min ⌊(n : ℝ)*x⌋₊ (n-1), by have := min_le_right ⌊(n : ℝ)*x⌋₊ (n-1); omega⟩
  have bounds (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : ((cell x).val : ℝ) ≤ n*x ∧ n*x ≤ ((cell x).val : ℝ)+1 := by
    have h₁ := Nat.floor_le (show 0 ≤ (n : ℝ)*x by positivity)
    have h₂ := Nat.lt_floor_add_one ((n : ℝ)*x)
    have h₃ : (n : ℝ)*x ≤ n := by simpa using mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have h₄ : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    dsimp [cell]
    by_cases h : ⌊(n : ℝ)*x⌋₊ ≤ n-1
    · rw [min_eq_left h]; exact ⟨h₁, h₂.le⟩
    · rw [min_eq_right (by omega)]
      have h₅ : ((n-1 : ℕ) : ℝ) ≤ (⌊(n : ℝ)*x⌋₊ : ℝ) := by exact_mod_cast (show n-1 ≤ ⌊(n : ℝ)*x⌋₊ by omega)
      exact ⟨h₅.trans h₁, by linarith⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i k => cell (p i k)) (by simp [Fintype.card_fun])
  refine ⟨i,j,hij,fun k => ?_⟩
  have hi := bounds (p i k) (hp i k).1 (hp i k).2
  have hj := bounds (p j k) (hp j k).1 (hp j k).2
  have he' : cell (p i k) = cell (p j k) := congrFun he k
  rw [he'] at hi
  apply (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).2
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul]
  apply abs_le.mpr
  constructor <;> nlinarith [hi.1,hi.2,hj.1,hj.2]

-- Prove2me | solution 1 for partition_parity_ono_polynomial_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:33:57.986184+00:00
-- url     : https://prove2.me/submissions/d54197b3-869e-4710-8ce7-6122efe5259c

import Mathlib

open Filter Polynomial Nat

theorem solution
    (normalize : ∀ g : ℚ[X], 0 < g.natDegree →
      (∀ n : ℕ, ∃ k : ℤ, g.eval (n : ℚ) = k) →
      (∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)) →
      ∀ N : ℕ, ∃ (a s b : ℕ) (c : ℕ → ℕ),
        N < a ∧ 0 < s ∧ 0 < b ∧ (∀ i ∈ Finset.range g.natDegree, 0 < c i) ∧
        ∀ n : ℕ, g.eval ((a + s * n : ℕ) : ℚ) =
          ↑(b * (1 + ∑ i ∈ Finset.range g.natDegree, c i * n ^ (i + 1))))
    (flipParity : ∀ b d : ℕ, 0 < b → 0 < d → ∀ c : ℕ → ℕ, (∀ i ∈ Finset.range d, 0 < c i) →
      ∃ n : ℕ, Fintype.card (Nat.Partition (b * (1 + ∑ i ∈ Finset.range d, c i * n ^ (i + 1)))) % 2 ≠
        Fintype.card (Nat.Partition b) % 2) :
    ∀ (g : ℚ[X]), 0 < g.natDegree →
      (∀ n : ℕ, ∃ k : ℤ, g.eval (n : ℚ) = k) →
      (∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)) →
      {n : ℕ | Even (Fintype.card (Nat.Partition ⌊g.eval (n : ℚ)⌋₊))}.Infinite ∧
      {n : ℕ | Odd (Fintype.card (Nat.Partition ⌊g.eval (n : ℚ)⌋₊))}.Infinite := by
  intro g hg hint hpos
  let f := fun n : ℕ => Fintype.card (Nat.Partition ⌊g.eval (n : ℚ)⌋₊)
  have hit (N r : ℕ) (hr : r < 2) : ∃ m : ℕ, f m % 2 = r ∧ N < m := by
    obtain ⟨a, s, b, c, ha, _, hb, hc, heval⟩ := normalize g hg hint hpos N
    obtain ⟨n, hn⟩ := flipParity b g.natDegree hb hg c hc
    have h₀ : f a = Fintype.card (Nat.Partition b) := by
      have h := heval 0
      simp at h
      simp [f, h]
    have hdiff : f (a + s * n) % 2 ≠ f a % 2 := by
      rw [h₀]
      simpa only [f, heval, Nat.floor_natCast] using hn
    by_cases h : f a % 2 = r
    · exact ⟨a, h, ha⟩
    · exact ⟨a + s * n, by omega, by omega⟩
  constructor
  · apply Set.infinite_iff_exists_gt.mpr
    intro N
    obtain ⟨m, hm, hN⟩ := hit N 0 (by decide)
    exact ⟨m, Nat.even_iff.mpr hm, hN⟩
  · apply Set.infinite_iff_exists_gt.mpr
    intro N
    obtain ⟨m, hm, hN⟩ := hit N 1 (by decide)
    exact ⟨m, Nat.odd_iff.mpr hm, hN⟩

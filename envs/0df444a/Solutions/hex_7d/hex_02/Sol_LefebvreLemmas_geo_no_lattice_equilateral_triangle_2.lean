-- Prove2me | solution 2 for LefebvreLemmas.geo_no_lattice_equilateral_triangle
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:51:39.683807+00:00
-- url     : https://prove2.me/submissions/240e858d-f19e-4c56-a97f-d3ccadd82225

import Mathlib

set_option autoImplicit false

private theorem sq3 {c D : ℤ} (h : c ^ 2 = 3 * D ^ 2) : D = 0 := by
  by_contra hD
  have hirr : Irrational (Real.sqrt 3) := by
    simpa using Nat.prime_three.irrational_sqrt
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hq : ((c : ℝ) / D) ^ 2 = 3 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hD')]; exact_mod_cast h
  have h3 : Real.sqrt 3 = |(c : ℝ) / D| := by rw [← hq, Real.sqrt_sq_eq_abs]
  exact hirr ⟨|(c : ℚ) / D|, by push_cast; rw [h3]⟩

private theorem equiAux {u1 u2 v1 v2 : ℤ}
    (h1 : u1 ^ 2 + u2 ^ 2 = (v1 - u1) ^ 2 + (v2 - u2) ^ 2)
    (h2 : (v1 - u1) ^ 2 + (v2 - u2) ^ 2 = v1 ^ 2 + v2 ^ 2) : u1 = 0 ∧ u2 = 0 := by
  have hX : u1 ^ 2 + u2 ^ 2 = v1 ^ 2 + v2 ^ 2 := h1.trans h2
  have hD : 2 * (u1 * v1 + u2 * v2) = v1 ^ 2 + v2 ^ 2 := by linear_combination h1
  have hc : (u1 * v2 - u2 * v1) ^ 2 = 3 * (u1 * v1 + u2 * v2) ^ 2 := by
    linear_combination (v1 ^ 2 + v2 ^ 2) * hX - (v1 ^ 2 + v2 ^ 2 + 2 * (u1 * v1 + u2 * v2)) * hD
  have h0 := sq3 hc
  constructor <;> nlinarith [sq_nonneg u1, sq_nonneg u2, sq_nonneg v1, sq_nonneg v2]

theorem solution (a b c : ℤ × ℤ) (hab : a ≠ b)
    (h1 : (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2)
    (h2 : (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2 = (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) : False := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  simp only at h1 h2
  obtain ⟨hu1, hu2⟩ := equiAux (u1 := b1 - a1) (u2 := b2 - a2) (v1 := c1 - a1) (v2 := c2 - a2)
    (by linear_combination h1) (by linear_combination h2)
  apply hab
  simp only [Prod.mk.injEq]
  constructor <;> linarith

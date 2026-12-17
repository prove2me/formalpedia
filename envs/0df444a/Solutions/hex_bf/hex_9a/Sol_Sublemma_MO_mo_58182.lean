-- Prove2me | solution 1 for Sublemma.MO.mo_58182
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:02.485906+00:00
-- url     : https://prove2.me/submissions/6bf696e0-9eb3-4784-a699-f4383dc92590

import Mathlib

set_option autoImplicit false

theorem solution : ∀ (c : ℂ) (N M : ℕ), Complex.exp c ≠ 1 →
  (∑ k ∈ Finset.Ico N (N+M+1), Complex.exp ((k : ℂ)*c)) =
    ((Complex.exp c)^(N+M+1) - (Complex.exp c)^N)/(Complex.exp c - 1) := by
  intro c N M hc
  have h : ∀ k : ℕ, Complex.exp ((k : ℂ) * c) = Complex.exp c ^ k := fun k => Complex.exp_nat_mul c k
  simp_rw [h]
  exact geom_sum_Ico hc (by omega)

-- Prove2me | solution 1 for GlobalTheory.IntFam.CoordPow.pow_law
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T09:37:31.560426+00:00
-- url     : https://prove2.me/submissions/cb5ead94-b643-4787-afd2-cc0dfd356f5a

import Mathlib

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open scoped CategoryTheory.Obj
noncomputable section

theorem solution {X Q : Type} [AddCommGroup X] [CommGroup Q] (p : X → Q) (t : X → X → Q)
    (ht : ∀ a b, t a b = p (a + b) * (p a)⁻¹ * (p b)⁻¹) (hadd : ∀ a a' b, t (a + a') b = t a b * t a' b)
    (hev : ∀ χ, p (-χ) = p χ) (k : ℕ) (α μ : X) : p (α + k • μ) = p α * (p μ ^ k * t μ α) ^ k := by
  have hp : ∀ a b, p (a + b) = t a b * p a * p b := fun a b => by
    rw [ht, mul_right_comm (p (a + b) * (p a)⁻¹), inv_mul_cancel_right, inv_mul_cancel_right]
  have ht0 : ∀ b, t 0 b = 1 := fun b => by
    have h := congrArg (· * (t 0 b)⁻¹) (hadd 0 0 b)
    simp only [add_zero, mul_inv_cancel, mul_inv_cancel_right] at h
    exact h.symm
  have hp0 : p 0 = 1 := by
    have h := ht 0 0
    rw [ht0, add_zero] at h
    simpa [eq_comm] using h
  have hneg : ∀ b, t (-μ) b = (t μ b)⁻¹ := fun b => by
    have h := hadd μ (-μ) b
    rw [add_neg_cancel, ht0] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have htmm : t μ μ = p μ ^ 2 := by
    have h := ht (-μ) μ
    rw [neg_add_cancel, hp0, hev, hneg] at h
    calc t μ μ = ((t μ μ)⁻¹)⁻¹ := (inv_inv _).symm
      _ = p μ ^ 2 := by rw [h]; simp [pow_two]
  have htk : ∀ k : ℕ, ∀ b, t (k • μ) b = t μ b ^ k := by
    intro k b
    induction k with
    | zero => rw [zero_smul, ht0, pow_zero]
    | succ k ih => rw [succ_nsmul, hadd, ih, pow_succ]
  have hpk : ∀ k : ℕ, p (k • μ) = p μ ^ (k * k) := by
    intro k
    induction k with
    | zero => rw [zero_smul, hp0, mul_zero, pow_zero]
    | succ k ih =>
      rw [succ_nsmul, hp, htk, ih, htmm, ← pow_mul, ← pow_add, ← pow_succ]
      congr 1; ring
  rw [add_comm, hp, htk, hpk, mul_pow, ← pow_mul]
  simp [mul_comm]

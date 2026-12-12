-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KillU.coeff_zero_of_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:31:14.856337+00:00
-- url     : https://prove2.me/submissions/b221a9ff-f026-4f6f-8550-1c129eaf9044

import Mathlib
open Polynomial
theorem solution {R : Type} [CommRing R] [Algebra ℂ R] (P : R[X]) (Λ : R →ₗ[ℂ] ℂ)
    (h : ∀ u : ℂ, Λ (P.eval (algebraMap ℂ R u)) = 0) (j : ℕ) : Λ (P.coeff j) = 0 := by
  classical
  set Q : ℂ[X] := ∑ k ∈ Finset.range (P.natDegree + 1), monomial k (Λ (P.coeff k)) with hQ
  have hev : ∀ u : ℂ, Q.eval u = 0 := by
    intro u
    have h1 := h u
    rw [Polynomial.eval_eq_sum_range, map_sum] at h1
    rw [hQ, Polynomial.eval_finset_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_monomial]
    have : P.coeff k * algebraMap ℂ R u ^ k = (u ^ k) • P.coeff k := by
      rw [← map_pow, Algebra.smul_def, mul_comm]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hQ0 : Q = 0 := Polynomial.funext (by simpa using hev)
  have hc := congrArg (fun q => q.coeff j) hQ0
  simp only [hQ, Polynomial.finset_sum_coeff, coeff_monomial, coeff_zero] at hc
  by_cases hj : j < P.natDegree + 1
  · simpa [Finset.sum_ite_eq, Finset.mem_range, hj] using hc
  · have : P.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [this]

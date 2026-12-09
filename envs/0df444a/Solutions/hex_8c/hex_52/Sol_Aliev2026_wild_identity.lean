-- Prove2me | solution 1 for Aliev2026.wild_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:08:51.767387+00:00
-- url     : https://prove2.me/submissions/d604ceb9-311e-4d07-a842-a0c1cb881b9c

import Definitions.hex_7d.hex_41.Def_Aliev2026_Defs
import Mathlib
open Aliev2026

theorem solution (t : Fin 7 → ℝ) (ht : Function.Injective t) (h0 : ∀ k, t k ≠ 0)
    (D : Derivation ℚ ℝ ℝ) (hD : ∀ k, D (t k) = 1 / t k) (x : Fin 3 → ℝ) :
    ∑ k, wildProfile D t k (ridgeArg (t k) x) = target x := by
  classical
  have gen : ∀ Q : Polynomial ℝ, Q.degree < 7 →
      ∑ k, lagrangeWeight t k * Q.eval (t k) = Q.eval 0 := by
    intro Q hQ
    have hinj : Set.InjOn t (Finset.univ : Finset (Fin 7)) := fun a _ b _ h => ht h
    have hdeg : Q.degree < (Finset.univ : Finset (Fin 7)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact_mod_cast hQ
    have key := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hinj hdeg)
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at key
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis,
      Polynomial.eval_prod, Lagrange.basisDivisor, Polynomial.eval_sub, Polynomial.eval_X] at key
    rw [key]
    unfold lagrangeWeight
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have h1 : t j - t i ≠ 0 := sub_ne_zero.mpr (fun h => hji (ht h))
    have h2 : t i - t j ≠ 0 := sub_ne_zero.mpr (fun h => hji (ht h).symm)
    field_simp
    ring
  set A := D (x 0) + 2 * x 2
  set B := x 1
  set Cc := D (x 1)
  set E := D (x 2)
  set P : Polynomial ℝ := Polynomial.C B + Polynomial.C A * Polynomial.X +
    Polynomial.C Cc * Polynomial.X ^ 2 + Polynomial.C E * Polynomial.X ^ 3 with hP
  have hdeg : (P ^ 2).degree < 7 := by
    have : (P ^ 2).degree ≤ 6 := by rw [hP]; compute_degree!
    exact lt_of_le_of_lt this (by decide)
  have hterm : ∀ k, wildProfile D t k (ridgeArg (t k) x) = lagrangeWeight t k * (P ^ 2).eval (t k) := by
    intro k
    unfold wildProfile ridgeArg
    have hk := h0 k
    have hD1 := hD k
    have hDu : D (x 0 + t k * x 1 + t k ^ 2 * x 2) =
        D (x 0) + t k * D (x 1) + x 1 * D (t k) + t k ^ 2 * D (x 2) + x 2 * (2 * t k * D (t k)) := by
      rw [map_add, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [hDu, hD1]
    simp only [hP, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    field_simp
    ring
  simp only [hterm]
  rw [gen _ hdeg]
  simp [hP, target, B]



-- Prove2me | solution 1 for PvsNP.fingerprint_parity_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T03:35:59.304734+00:00
-- url     : https://prove2.me/submissions/148d8c7c-f093-4423-a6e9-a25e39c0cfc1

import Mathlib

open Polynomial
open scoped BigOperators

set_option autoImplicit false

/-- Multiplying the minimal polynomials of the queried points produces an
undetectable coefficient change with a nonzero value at the withheld point. -/
theorem solution {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (queries : Finset L) (target : K)
    (avoid : ∀ x ∈ queries, x ≠ algebraMap K L target) :
    ∃ p : K[X],
      p.eval target ≠ 0 ∧
      p.natDegree ≤ queries.card * Module.finrank K L ∧
      ∀ x ∈ queries, aeval x p = 0 := by
  classical
  have integral (x : L) : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have notRoot (x : L) (hx : x ∈ queries) : (minpoly K x).eval target ≠ 0 := by
    intro root
    obtain ⟨q, factor⟩ := dvd_iff_isRoot.mpr root
    have q_ne : q ≠ 0 := by
      intro q_zero
      exact (minpoly.ne_zero (integral x)) (by simp [factor, q_zero])
    have q_root : aeval x q = 0 := by
      have key := minpoly.aeval K x
      rw [factor, map_mul, map_sub, aeval_X, aeval_C] at key
      exact (mul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr (avoid x hx))
    have smaller := natDegree_le_of_dvd (minpoly.dvd K x q_root) q_ne
    rw [factor, natDegree_mul (X_sub_C_ne_zero target) q_ne, natDegree_X_sub_C] at smaller
    omega
  refine ⟨∏ x ∈ queries, minpoly K x, ?_, ?_, ?_⟩
  · change (evalRingHom target) (∏ x ∈ queries, minpoly K x) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr notRoot
  · apply (natDegree_prod_le _ _).trans
    calc
      (∑ x ∈ queries, (minpoly K x).natDegree) ≤ ∑ _ ∈ queries, Module.finrank K L := by
        apply Finset.sum_le_sum
        intro x _
        exact minpoly.natDegree_le x
      _ = queries.card * Module.finrank K L := by simp
  · intro x hx
    exact minpoly.dvd_iff.mp (Finset.dvd_prod_of_mem (minpoly K) hx)

-- Prove2me | solution 1 for NotMicrocrypt.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T12:44:13.239697+00:00
-- url     : https://prove2.me/submissions/0a99f852-b56a-4488-b1e1-5b0c59532cc8

import Mathlib
import Definitions.hex_6c.hex_4b.Def_NotMicrocrypt_Dist

open scoped BigOperators Matrix ComplexOrder
open NotMicrocrypt

theorem solution {X : Type} [Fintype X] (P Q R : X → ℝ)
    (hP : IsDist P) (hQ : IsDist Q) (_hR : IsDist R) :
    ((bhatt P Q : ℂ) = NotMicrocrypt.inner (qsample P) (qsample Q)) ∧
      hell P Q = norm2 (qsample P - qsample Q) ∧
      hell P Q ^ 2 = 2 - 2 * bhatt P Q ∧
      hell P R ≤ hell P Q + hell Q R := by
  have hell_eq_norm (A B : X → ℝ) : hell A B = norm2 (qsample A - qsample B) := by
    unfold hell norm2
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    simp only [Pi.sub_apply, qsample, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  refine ⟨?_, hell_eq_norm P Q, ?_, ?_⟩
  · simp only [bhatt, NotMicrocrypt.inner, qsample, Complex.ofReal_sum, Complex.star_def,
      Complex.conj_ofReal]
    apply Finset.sum_congr rfl
    intro x _
    rw [Real.sqrt_mul (hP.1 x), Complex.ofReal_mul]
  · unfold hell bhatt
    rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)]
    calc
      (∑ x, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2) =
          ∑ x, (P x + Q x - 2 * Real.sqrt (P x * Q x)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [sub_sq, Real.sq_sqrt (hP.1 x), Real.sq_sqrt (hQ.1 x), Real.sqrt_mul (hP.1 x)]
        ring
      _ = 2 - 2 * ∑ x, Real.sqrt (P x * Q x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP.2, hQ.2]
        norm_num
  · let v (A : X → ℝ) : EuclideanSpace ℂ X := WithLp.toLp 2 (qsample A)
    have hell_eq_dist (A B : X → ℝ) : hell A B = dist (v A) (v B) := by
      rw [hell_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq]
      rfl
    rw [hell_eq_dist P R, hell_eq_dist P Q, hell_eq_dist Q R]
    exact dist_triangle (v P) (v Q) (v R)

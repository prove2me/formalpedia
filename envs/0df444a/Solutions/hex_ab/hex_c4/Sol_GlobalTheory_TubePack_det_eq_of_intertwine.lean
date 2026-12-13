-- Prove2me | solution 1 for GlobalTheory.TubePack.det_eq_of_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:40:55.40495+00:00
-- url     : https://prove2.me/submissions/8bd5fa8b-e976-4188-acb4-eeb5110bba44

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (e : ι ≃ Fin r) (U : Matrix ι ι ℂ) (A : Matrix ι (Fin r) ℂ) (B : Matrix (Fin r) ι ℂ) (M : Matrix (Fin r) (Fin r) ℂ) (hAB : A * B = 1) (h : U * A = A * M) : U.det = M.det := by
  set A' : Matrix ι ι ℂ := A.submatrix id e with hA'
  set B' : Matrix ι ι ℂ := B.submatrix e id with hB'
  set M' : Matrix ι ι ℂ := M.submatrix e e with hM'
  have h1 : A' * B' = 1 := by
    have := Matrix.submatrix_mul_equiv A B id e id
    rw [hAB] at this
    rw [hA', hB', this]; simp
  have h2 : B' * A' = 1 := mul_eq_one_comm.mp h1
  have h3 : U * A' = A' * M' := by
    ext i j
    have := congr_fun (congr_fun h i) (e j)
    simp only [A', M', Matrix.mul_apply, Matrix.submatrix_apply, id] at this ⊢
    rw [this]
    exact (Equiv.sum_comp e (fun k => A i k * M k (e j))).symm
  have h4 : U = A' * M' * B' := by
    rw [← h3, Matrix.mul_assoc, h1, Matrix.mul_one]
  have h5 : U.det = M'.det := by
    rw [h4, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, h2]
    simp
  rw [h5, hM']
  exact Matrix.det_submatrix_equiv_self e M

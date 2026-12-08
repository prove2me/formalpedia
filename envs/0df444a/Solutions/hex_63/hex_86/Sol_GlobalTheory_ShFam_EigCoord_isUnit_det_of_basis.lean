-- Prove2me | solution 1 for GlobalTheory.ShFam.EigCoord.isUnit_det_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:45:37.197109+00:00
-- url     : https://prove2.me/submissions/bcacc19e-747d-4ae0-90c0-e2c9037fbd1e

import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false

theorem solution {R : Type} [CommRing R]
    {M ι : Type} [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
    (B B' : Module.Basis ι R M) (A : Matrix ι ι R)
    (h : ∀ i, B' i = ∑ j, A i j • B j) : IsUnit A.det := by
  have hA : B.toMatrix B' = A.transpose := by
    ext i j
    simp only [Module.Basis.toMatrix_apply, Matrix.transpose_apply]
    rw [h j]
    simp [Finsupp.single_apply]
  have hunit := B.isUnit_det B'
  rw [Module.Basis.det_apply, hA, Matrix.det_transpose] at hunit
  exact hunit


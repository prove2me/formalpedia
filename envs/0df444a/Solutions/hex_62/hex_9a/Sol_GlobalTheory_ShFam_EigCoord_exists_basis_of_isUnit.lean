-- Prove2me | solution 1 for GlobalTheory.ShFam.EigCoord.exists_basis_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:44:29.177569+00:00
-- url     : https://prove2.me/submissions/c429c286-489f-48ca-813d-2d7e4121aa83

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option autoImplicit false

theorem solution {R : Type} [CommRing R] {M ι : Type}
    [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι R M) (A : Matrix ι ι R) (h : IsUnit A.det) :
    ∃ B' : Module.Basis ι R M, ∀ i, B' i = ∑ j, A i j • B j := by
  refine ⟨B.map (Matrix.toLinearEquiv B A.transpose (by simpa using h)), ?_⟩
  intro i
  simp [Module.Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self,
    Matrix.transpose_apply]

#print axioms solution

example {R : Type} [CommRing R] {M ι : Type}
    [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι R M) (A : Matrix ι ι R) (h : IsUnit A.det) :
    ∃ B' : Module.Basis ι R M, ∀ i, B' i = ∑ j, A i j • B j :=
  solution B A h

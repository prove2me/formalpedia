-- Prove2me | solution 1 for GlobalTheory.RegSSClass.isSemisimple_of_charpoly_separable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:32:55.72531+00:00
-- url     : https://prove2.me/submissions/8c3bc388-c0de-4b4a-a0b0-f71f91a14515

import Mathlib
set_option autoImplicit false

theorem solution {K : Type} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (h : A.charpoly.Separable) : Module.End.IsSemisimple (Matrix.toLin' A) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.squarefree
  have : Matrix.toLin' A = Matrix.toLinAlgEquiv' A := rfl
  rw [this, Polynomial.aeval_algEquiv, AlgEquiv.toAlgHom_eq_coe, AlgHom.comp_apply,
    Matrix.aeval_self_charpoly]
  simp

-- Prove2me | solution 1 for HKOT23.FiniteSampler.special_unitary_tensor_embedding
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:41:31.53963+00:00
-- url     : https://prove2.me/submissions/25e9671f-3484-448d-ace9-bcd70c89960e

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix
open scoped Kronecker
theorem solution {I J X : Type*}
    [Fintype I] [Fintype J] [Fintype X] [DecidableEq I] [DecidableEq J] [DecidableEq X]
    (e : I × J ≃ X) :
    ∃ F : Matrix.specialUnitaryGroup I ℂ →* Matrix.specialUnitaryGroup X ℂ,
      Continuous F ∧ ∀ U, (F U).val =
        Matrix.reindex e e (U.val ⊗ₖ (1 : Matrix J J ℂ)) := by
  have hmul : ∀ A B : Matrix I I ℂ, Matrix.reindex e e (A ⊗ₖ (1 : Matrix J J ℂ)) *
        Matrix.reindex e e (B ⊗ₖ (1 : Matrix J J ℂ)) = Matrix.reindex e e ((A * B) ⊗ₖ (1 : Matrix J J ℂ)) := by
    intro A B
    have := Matrix.mul_kronecker_mul A B (1 : Matrix J J ℂ) (1 : Matrix J J ℂ)
    rw [mul_one] at this
    rw [this]
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  have hone : Matrix.reindex e e ((1 : Matrix I I ℂ) ⊗ₖ (1 : Matrix J J ℂ)) = 1 := by
    rw [Matrix.one_kronecker_one]; simp
  have hdet : ∀ U : Matrix.specialUnitaryGroup I ℂ,
      (Matrix.reindex e e (U.val ⊗ₖ (1 : Matrix J J ℂ))).det = 1 := by
    intro U
    rw [Matrix.det_reindex_self, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
      (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2, one_pow]
  have hstar : ∀ U : Matrix.specialUnitaryGroup I ℂ,
      star (Matrix.reindex e e (U.val ⊗ₖ (1 : Matrix J J ℂ))) *
        Matrix.reindex e e (U.val ⊗ₖ (1 : Matrix J J ℂ)) = 1 := by
    intro U
    have h1 : star U.val * U.val = 1 := (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1)
    have : star (Matrix.reindex e e (U.val ⊗ₖ (1 : Matrix J J ℂ))) =
        Matrix.reindex e e ((star U.val) ⊗ₖ (1 : Matrix J J ℂ)) := by
      ext a b
      simp only [Matrix.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, RCLike.star_def]
      split_ifs <;> simp_all
    rw [this, hmul, h1, hone]
  let f : Matrix.specialUnitaryGroup I ℂ → Matrix.specialUnitaryGroup X ℂ := fun U =>
    ⟨Matrix.reindex e e (U.val ⊗ₖ (1 : Matrix J J ℂ)),
      Matrix.mem_specialUnitaryGroup_iff.mpr
        ⟨Matrix.mem_unitaryGroup_iff'.mpr (hstar U), hdet U⟩⟩
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, ?_, fun U => rfl⟩
  · apply Subtype.ext
    show Matrix.reindex e e ((1 : Matrix I I ℂ) ⊗ₖ (1 : Matrix J J ℂ)) = 1
    exact hone
  · intro U V
    apply Subtype.ext
    show Matrix.reindex e e ((U.val * V.val) ⊗ₖ (1 : Matrix J J ℂ)) = _
    rw [← hmul]; rfl
  · show Continuous f
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun U : Matrix.specialUnitaryGroup I ℂ => U.val) := continuous_subtype_val
    have h2 : Continuous (fun A : Matrix I I ℂ => A ⊗ₖ (1 : Matrix J J ℂ)) := by
      unfold Matrix.kroneckerMap
      refine continuous_matrix fun a b => ?_
      simp only [Matrix.of_apply]
      exact (continuous_apply_apply a.1 b.1).mul continuous_const
    exact (continuous_matrix fun a b => continuous_apply_apply (e.symm a) (e.symm b)).comp (h2.comp h1)

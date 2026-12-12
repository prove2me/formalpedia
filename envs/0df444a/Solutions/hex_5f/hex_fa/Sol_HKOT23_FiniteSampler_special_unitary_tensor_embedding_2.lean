-- Prove2me | solution 2 for HKOT23.FiniteSampler.special_unitary_tensor_embedding
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:20:04.820652+00:00
-- url     : https://prove2.me/submissions/fbd75b8e-a811-443e-9bc3-b6078146dc5b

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
  let f (A : Matrix I I ℂ) := Matrix.reindexRingEquiv ℂ e (A ⊗ₖ (1 : Matrix J J ℂ))
  have hm (A B : Matrix I I ℂ) : f (A*B)=f A*f B := by
    change Matrix.reindexRingEquiv ℂ e ((A*B)⊗ₖ(1 : Matrix J J ℂ)) = _
    rw [← mul_one (1 : Matrix J J ℂ),Matrix.mul_kronecker_mul,map_mul]
  have h1 : f 1 = 1 := by
    change Matrix.reindexRingEquiv ℂ e ((1 : Matrix I I ℂ)⊗ₖ(1 : Matrix J J ℂ)) = _
    rw [Matrix.one_kronecker_one,map_one]
  have hs (A : Matrix I I ℂ) : f Aᴴ = (f A)ᴴ := by
    ext x y
    simp [f,Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,
      Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.one_apply,eq_comm]
    split_ifs <;> simp
  have H (U : Matrix.specialUnitaryGroup I ℂ) : f U.val ∈ Matrix.specialUnitaryGroup X ℂ := by
    obtain ⟨hu,hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp U.property
    have H := Matrix.mem_unitaryGroup_iff.mp hu
    change U.val*U.valᴴ=1 at H
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_,?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      change f U.val * (f U.val)ᴴ = 1
      rw [← hs,← hm,H,h1]
    · change (Matrix.reindex e e (U.val ⊗ₖ (1 : Matrix J J ℂ))).det = 1
      rw [Matrix.det_reindex_self,Matrix.det_kronecker,hd,Matrix.det_one,one_pow,one_pow,mul_one]
  let F : Matrix.specialUnitaryGroup I ℂ →* Matrix.specialUnitaryGroup X ℂ :=
    { toFun := fun U => ⟨f U.val,H U⟩
      map_one' := Subtype.ext h1
      map_mul' := fun U V => Subtype.ext (hm U.val V.val) }
  refine ⟨F,?_,fun _ => rfl⟩
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  change Continuous (fun U : Matrix.specialUnitaryGroup I ℂ =>
    U.val (e.symm i).1 (e.symm j).1 * (1 : Matrix J J ℂ) (e.symm i).2 (e.symm j).2)
  have H : Continuous (fun U : Matrix.specialUnitaryGroup I ℂ => U.val (e.symm i).1 (e.symm j).1) :=
    (continuous_apply (e.symm j).1).comp ((continuous_apply (e.symm i).1).comp
      (continuous_subtype_val : Continuous (fun U : Matrix.specialUnitaryGroup I ℂ => U.val)))
  exact H.mul continuous_const

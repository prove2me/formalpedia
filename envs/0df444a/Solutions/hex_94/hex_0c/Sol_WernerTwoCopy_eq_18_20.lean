-- Prove2me | solution 1 for WernerTwoCopy.eq_18_20
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T08:07:07.555114+00:00
-- url     : https://prove2.me/submissions/dd74c7ca-10b5-4fc1-acbd-0afe64c90ca5

import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_0e.hex_4f.Def_WernerTwoCopy_Vec

open Matrix hiding vec
open WernerTwoCopy
open scoped ComplexOrder

theorem solution (d1 d2 : ℕ) :
    (∃ e : Matrix (Fin d1) (Fin d2) ℂ ≃ₗ[ℂ] (Fin d1 × Fin d2 → ℂ), ⇑e = vec) ∧
    (∀ X Y : Matrix (Fin d1) (Fin d2) ℂ, star (vec X) ⬝ᵥ vec Y = frobInner X Y) ∧
    (∀ X : Matrix (Fin d1) (Fin d2) ℂ, vecNormSq (vec X) = frobSq X) ∧
    (∀ X Y : Matrix (Fin d1) (Fin d2) ℂ, tr2 (outer (vec X) (vec Y)) = X * Yᴴ) ∧
    (∀ X Y : Matrix (Fin d1) (Fin d2) ℂ, tr1 (outer (vec X) (vec Y)) = (Yᴴ * X)ᵀ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let e : Matrix (Fin d1) (Fin d2) ℂ ≃ₗ[ℂ] (Fin d1 × Fin d2 → ℂ) :=
      { toFun := vec
        invFun := fun x i j => x (i, j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨e, rfl⟩
  · intro X Y
    simp only [dotProduct, Pi.star_apply, frobInner, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.conjTranspose_apply, vec, Fintype.sum_prod_type]
    exact Finset.sum_comm
  · intro X
    simp only [vecNormSq, frobSq, vec, Fintype.sum_prod_type]
  · intro X Y
    ext i j
    simp only [tr2, outer, vecMulVec_apply, Pi.star_apply, vec, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  · intro X Y
    ext i j
    simp only [tr1, outer, vecMulVec_apply, Pi.star_apply, vec, Matrix.transpose_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
